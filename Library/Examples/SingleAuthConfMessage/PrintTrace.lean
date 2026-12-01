module

import all Library.Examples.SingleAuthConfMessage.Printing
public import Library.Examples.SingleAuthConfMessage.Printing

import all Library.Examples.SingleAuthConfMessage.SanityChecks

open DY

namespace DY.Example.SingleAuthConfMessage

def do_print [ExecTraceTypes]
  {α : Type} (run : Traceful α) (toString : ExecTrace → String) : IO Bool := do
  let stdout ← IO.getStdout
  let (result, tr) := run.run DY.Trace.empty
  stdout.putStr (toString tr.val)
  return result.isSome


public def print_trace (args : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  let selection : Option Nat := ((args[0]?).map (fun x => x.toNat?.getD 0)).getD (some 0)

  let status : Bool ← match selection with
    | some 0 => DY.Example.SingleAuthConfMessage.do_print DY.Example.SingleAuthConfMessage.honestProtocolRun DY.Example.SingleAuthConfMessage.traceToStr
    | some 1 => DY.Example.SingleAuthConfMessage.do_print DY.Example.SingleAuthConfMessage.compromisedProtocolRun DY.Example.SingleAuthConfMessage.traceToStr
    | _ => stderr.putStrLn "no scenario selected"; return 1
  if status then
    return 0
  else
    stderr.putStrLn "protocol run failed; stdout contains the trace up to failure."
    return 1

public def main := print_trace

end DY.Example.SingleAuthConfMessage
