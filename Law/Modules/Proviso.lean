import Law.Modules.Proviso.Surface

/-! # Proviso

Import this module to write a document in Proviso. The language is in
`Law.Modules.Proviso.Surface`. This module adds one thing: a document is
compiled when the file that holds it ends. -/
namespace Legislation.Proviso
open Lean Elab Command

@[command_elab Lean.Parser.Command.eoi] def compileAtEndOfFile : CommandElab := fun _ => do
  let c ← cursor.get
  if c.sentences.isEmpty && c.pending.isEmpty && c.unread.isEmpty then return
  if c.home.isAnonymous then compileDocument else
    let ns := mkIdent c.home
    elabCommand (← `(namespace $ns))
    try compileDocument finally elabCommand (← `(end $ns))
end Legislation.Proviso
