module

public import DY.Trace
public import DY.Bytes
public import DY.Label.Basic
public import DY.Actions.PersistentLocalState
public import DY.Actions.Random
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

public section compromise
variable [ExecTrace.Def] [ExecTrace has% Compromise]

def compromiseParticipantAuthentication
  (participant : Participant): Traceful Nat := do
  appendEntry (Compromise.Event.Authentication participant)

def compromiseParticipantConfidentiality
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  (participant : Participant): Traceful Nat := do
  let r ← appendEntry (Compromise.Event.Confidentiality participant)
  publishCompromisedMessages r
  return r

def compromiseMessageConfidentiality
  [ExecTrace.Has TracePart.Exec]
  [ExecTrace has% Network]
  (participant : Participant) (nonce : Nat): Traceful Nat := do
  let r ← appendEntry (Compromise.Event.MessageConfidentiality participant nonce)
  publishCompromisedMessages r
  return r

end compromise


public section send_recv
variable [ExecTrace.Def] [ExecTrace.Has TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]

def sendAuthenticatedConfidential (sender receiver : Participant) (msg: Bytes): Traceful Nat := do
  let confidentiality_nonce ← getTimestamp
  let entry := ({sender, receiver, payload:=msg, info:={confidentiality_nonce, from_attacker:=false}}: TracePart.Exec)
  appendEntry entry

def receiveAuthenticatedConfidential (sender receiver : Participant) (handle: Nat): Traceful Bytes := do
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload


-- Attacker functions
def sendAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (msg: Bytes) (comp_handle: Nat): Traceful Nat := do
  -- check compromise
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry = .Authentication sender)
  -- send
  let confidentiality_nonce ← getTimestamp
  let entry := ({sender, receiver, payload:=msg, info:={confidentiality_nonce, from_attacker:=true}}: TracePart.Exec)
  appendEntry entry

def receiveAuthenticatedConfidentialAttacker [ExecTrace has% Compromise]
  (sender receiver : Participant) (handle comp_handle: Nat): Traceful Bytes := do
  let comp_entry: Compromise.TracePart.Exec ← getEntryExtended comp_handle
  guard (comp_entry.participant = receiver)
  let entry: TracePart.Exec ← getEntryExtended handle
  guard (entry.receiver = receiver)
  guard (entry.sender = sender)
  return entry.payload

end send_recv
