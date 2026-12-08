# Finding a provision

Start with the [section index](../COVERAGE.md#section-index) if you have a bill citation. Each row links to the file that defines the listed terms. The [drafting guide](../README.md#draft-a-definition-and-use-it) shows how one provision uses another.

| What you want to read or change | Where to look |
|---|---|
| Definition syntax, evaluation, receipts, and legal consequences | [Core language](Core/Language.lean), [drafting syntax](Core/Drafting.lean), [evidence ledger](Core/RecordBook.lean) |
| The Delaware subject types and primitive evidence an application can supply | [Types](Delaware/Vocabulary/Types.lean), [evidence vocabulary](Delaware/Vocabulary/Evidence.lean) |
| Proposed Chapter 80, the regulatory sandbox | [Chapter 80](Delaware/Chapter80). The topics include admission, governance, testing, records, and transactions. |
| Proposed Chapter 81, the AI Company Act | [Chapter 81](Delaware/Chapter81). Follow the bill’s subchapters from general provisions and formation through winding up, litigation, and taxation. |
| A definition imported from existing law | [Delaware authorities](Authorities/Delaware), [federal authorities](Authorities/Federal) |
| Effective dates, expiry, and unresolved references | [Calendar](Delaware/Calendar.lean), [sunset](Delaware/Sunset.lean), [open questions](Delaware/OpenQuestions.lean) |
| Membership proofs and institutional powers | [Membership proofs](Delaware/Proofs/Membership.lean), [institutional examples](Delaware/Institutions.lean) |
| The fictional record or a reader lookup | [Example](Reader/Example.lean), [reader index](Reader/Index.lean), [command line](../Main.lean) |

For example, § 81-405 imposes loyalty on the member. Its guard calls `member`, which replays the formation and transfer record. A positive answer therefore depends on the transfer conditions and the effective filing date. [Duty of loyalty](Delaware/Chapter81/MemberRelations/Conduct.lean) · [Membership](Delaware/Chapter81/MemberRelations/Membership.lean) · [Transfer requirements](Delaware/Chapter81/Interests/TransferRequirements.lean) · [Filing dates](Delaware/Chapter81/General/FilingDates.lean)

Applications can use `import Law` for the public library or `import Law.Core` for the reusable language. `Law.Delaware.Chapter80` and `Law.Delaware.Chapter81` import the corresponding chapter with its legal dependencies. Earlier module names also work through [compatibility imports](../compat/Law).
