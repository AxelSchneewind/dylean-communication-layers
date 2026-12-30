module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
import DY.Meta.Step

import all DY.Trace.Invariant

public import DyleanExtensions
public import DyleanExtensions.Trace.Reachability
public import DyleanExtensions.Trace.Invariant
public import DyleanExtensions.Manipulation

import all DY.Trace.Manipulation

public import Library.Communication.AuthenticatedConfidential.Core

namespace DY.Communication.AuthenticatedConfidential

variable [Bytes.Def]

section compromise
variable [ExecTrace.Def] [ExecTrace has% Compromise]

public
def compromiseParticipantAuthentication
  (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.Event.Authentication participant)

public
def compromiseParticipantConfidentiality
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  (participant : Participant): Traceful Nat := do
  let r ← appendEntry (Compromise.Event.Confidentiality participant)
  publishCompromisedMessages r
  return r

end compromise


section send_recv
variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec]

public
def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- Attacker functions
public
def sendAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = sender)
  let entry := ({sender, receiver, payload:=msg}: TracePart.Exec)
  appendEntry entry

public
def receiveAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (handle comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload

end send_recv
