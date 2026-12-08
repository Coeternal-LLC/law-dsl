import Lake
open Lake DSL
/- Draft § 1 “Subtitle V. Artificial Intelligence.”
   Build the legislative library, its executable reader, and the checks that exercise it. -/
package Legislation where
  version := v!"0.1.0"

@[default_target] lean_lib Law where
  roots := #[]
  globs := #[.one `Law, .one `Law.Core, .one `Law.Delaware, .one `Law.Authorities,
    .submodules `Law.Core, .submodules `Law.Library, .submodules `Law.Modules, .submodules `Law.Delaware,
    .submodules `Law.Authorities, .submodules `Law.Reader]

/- Draft § 1 “Subtitle V. Artificial Intelligence.”
   Existing consumers may continue to import the original module names. -/
@[default_target] lean_lib PreviousImports where
  srcDir := "compat"
  roots := #[
    `Law.Administration, `Law.Analysis, `Law.Calendar, `Law.CompanyAct,
    `Law.Conservation, `Law.CrossReferences, `Law.Definitions, `Law.DelawareCode,
    `Law.Drafting, `Law.Evidence, `Law.Example, `Law.Filings,
    `Law.Governance, `Law.Index, `Law.Institutions, `Law.Language,
    `Law.Membership, `Law.OpenQuestions, `Law.OrganicLaw, `Law.Proceedings,
    `Law.RecordBook, `Law.Sandbox, `Law.Sources, `Law.Supplement,
    `Law.Temporal, `Law.Types, `Law.WindingUp]
@[default_target] lean_lib Checks
@[default_target] lean_exe legis where
  root := `Main
  moreLinkArgs := if System.Platform.isOSX then #["-Wl,-no_data_const"] else #[]
