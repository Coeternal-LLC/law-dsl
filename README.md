# Executable legislation in Lean 4

This package implements a typed drafting language and uses it to write provisions of the June 2, 2026 Delaware AI Companies proposal. A statutory definition has one body. The interpreter evaluates that body, the reader expands it, and other provisions can cite it by name. The original bill, with its printed line numbers, is included. [Bill text](sources/AI-Companies-draft.txt) · [Coverage and public authorities](COVERAGE.md)

The [source guide](Law/README.md) locates the language, the two proposed chapters, their external authorities, and the reader.

## Run the bill

From this directory, with Lean’s `lake` on the path, run the following. The toolchain file pins Lean 4.36.0. The package uses the Lean distribution and its standard library.

```sh
lake build
lake exe legis demo
lake exe legis why 'adequately capitalized'
lake exe legis meaning 'AI agent'
lake exe legis section 81-405
lake exe legis gaps
lake exe legis sunset
```

The build checks the library, statutory examples, negative typing examples, and proofs. `list` prints the searchable drafting index. `meaning` expands a symbol or indexed phrase to its operands, statutory sources, evidence questions and open branches. `why` also displays the value and reference for each available receipt. Reader queries use a fictional case. Applications supply their own subjects and records through the library. [Example case](Law/Reader/Example.lean) · [Reader](Main.lean)

In the example the founder holds the only interest immediately before a transfer. At its effective time the buyer becomes the member and owes the AIC loyalty under § 81-405. The seller’s old instrument still exists in the record. Querying that record at the later time establishes that the seller has ceased to be the member. Two theorems cover arbitrary books and query times within this model. Two successful current membership claims identify the same person, and an individual established as a member appears as a transferee in the history. [Register](Law/Delaware/Chapter81/MemberRelations/Membership.lean) · [Proofs](Law/Delaware/Proofs/Membership.lean)

## Draft a definition and use it

> § 81-102(14). “Individual” means a living human being.

```lean
def individual (h : Human) : Condition :=
  under "§ 81-102(14)" define "individual" as
    fact (.individualStatus h .living)
```

> § 81-102(18). “Member representative” means an individual designated by the member to take action by or on behalf of the member.

```lean
def representative (c : Company) (r : Register c) (m : Person) (h : Human) : Condition :=
  under "§ 81-102(18)" define "member representative" as
    individual h AND member c r m AND fact (.appointment c m h .designatedToActOnBehalf)
```

> § 81-405. The member owes the AIC fiduciary duties of loyalty and care.

```lean
def loyalty (c : Company) (r : Register c) (m : Person) : Norm :=
  provision "§ 81-405" when
    actInForce AND member c r m
  yields .must forAct ⟨c, .person m, .person (.company c), .exerciseLoyalty⟩
```

These examples use the Delaware vocabulary after `import Law`, in its namespace with `open Legislation`. A drafter can add another definition or consequence in the same way. Membership is itself a term derived from formation, transfer and cessation. Passing an organization to `individual`, using an act from company A in a rule for company B, or offering a receipt for the expression `member c r m` fails elaboration. [Language](Law/Core/Language.lean) · [Delaware definitions](Law/Delaware/Chapter81/General/Definitions.lean) · [Member duties](Law/Delaware/Chapter81/MemberRelations/Conduct.lean)

## Draft in controlled legal English

> **[old Proviso]** This section describes the first drafting surface, `Law.Modules.LegalEnglish`. A second surface is drafted in `Law/Modules/Proviso.lean`: sentences are written once, defined terms are shared by the whole document, and `"original" read as "substitute"` keeps text that does not parse.

Import `Law.Modules.LegalEnglish` to write operative sentences verbatim. A `phrasebook` declares the typed readings available to a clause. Its parameters carry the identified subjects of the provision. The same parameters reach its evidence questions and its consequence. Each primitive reading is a drafting choice that needs review.

| Construction | Lean meaning |
|---|---|
| `A and B`, `A or B`, `it is false that A` | Conjunction, disjunction and negation of evidentiary conditions |
| `X shall`, `X shall not`, `X may`, `X has power to`, `X is recognized as` | Duty, prohibition, permission, power and recognition |
| `when` in a rule | Condition for applying the rule |
| `only when` in a limit | Necessary condition attached to an independent grant for the same act and force |
| `A plus B`, `A minus B`, `A exceed B` | Addition, subtraction and strict comparison of quantities with compatible units |
| `is`, `is included in`, `comprise` | Equality, membership and exhaustive enumeration in a proposition that the drafter can prove |

For a transitive verb, use `composing Nouns with Verbs(arguments)`. In “The trustee may pay the agent”, the parser resolves “the trustee” and “the agent” in the noun book and applies the verb book’s “pay” to those two values in order. Both books receive the same context arguments. The same nouns can occur in conditions such as “the trustee holds office”. Lean checks the parameter types. This construction accepts definite direct objects beginning with “the”.

Use `using Book(arguments)` to restrict lookup to the selected phrasebook. Unknown phrases and mixed, ungrouped conjunctions and disjunctions fail to compile. Name a subcondition to express its grouping. The charter uses this form throughout its numbered clauses. [Grammar](Law/Modules/LegalEnglish.lean) · [Checked examples](Checks.lean) · [Charter reader](https://coeternal-llc.github.io/coeternal-charter/)

## Supply facts and decisions

The drafting command `evidence_vocabulary` declares each primitive question’s subjects, answer sort, source, and competent issuer. A receipt fixes a single question and its answer, the evidence reference, valid interval, and recording time. The supplied ledger also scopes a record to an observer or makes it public. Two conflicting receipts at the same latest record time leave that question unresolved. A court decision indexed by one case, or a finding about one resident in a breach, cannot silently move to another. [Vocabulary](Law/Delaware/Vocabulary/Evidence.lean) · [Drafting command](Law/Core/Drafting.lean) · [Ledger](Law/Core/RecordBook.lean)

An application imports `Law`, constructs dated `Entry Question Person` values at its evidence boundary, calls `Legislation.records`, and sends the resulting book and a `View` to `Term.eval` or `Rule.apply?`. The view supplies the observer, the time being assessed and the time through which the record is known. A successful application of a rule carries the force, the specific legal action, and a Lean proof that this rule’s condition evaluated to true for this book and view. The original rule carries its deadline, interval or amount where the translation specifies one. Inspect the condition directly to distinguish false from unknown. [Working receipt and rule examples](Checks.lean)

Applications authenticate documents, bind external identities to the correct typed IDs, and decide which witness observations to admit. An external-law receipt must also identify the issuing body and its provision or order. Open-textured factual predicates such as ability to continue as a going concern can be stipulated. The capital formula, the effective status of the transfer, and the ensuing duty have no receipt constructors.

## Time, powers and analysis

The calendar example assumes enactment on March 1, 2027, implementation by notice on April 1, 2027, and registration on June 1, 2029. The same provisions calculate an October 1, 2029 sandbox end, March 1, 2030 statutory expiry, and June 1, 2031 test deadline. The finite-state checker explores early and late registration from the same implementation date. It returns the path to late registration as a counterexample to every test deadline necessarily preceding expiry. The dates are assumptions for this example. [Calendar](Law/Delaware/Calendar.lean) · [Finite-state checker](Law/Core/Temporal.lean) · [Checked dates](Checks.lean)

The library includes scoped powers and revocation, proof of a power’s root, duty histories with certified discharge or reparation, rule priorities, source rank, and finite position analysis. The Delaware examples wire these facilities to ex-officio meeting designations, the signed-record duty, and the distribution restriction. The SMT exporter accepts a ground fragment over complete evidence assignments. For example, `lake exe legis smt committeeApproved` emits an SMT-LIB ballot constraint. `z3` is optional. [Powers and duties](Law/Core/Governance.lean) · [Institutional examples](Law/Delaware/Institutions.lean) · [Source rank](Law/Core/Sources.lean) · [Analysis](Law/Core/Analysis.lean)

## Reading the results

The bill’s literal prospective eligibility test encounters an undefined expression in § 8005(b)(2). The model separately recognizes documentary evidence of an actual committee decision and authorization, and applies § 81-201(d) to an effective qualifying certificate. This lets the historical register answer who acquired the interest while eligibility for a proposed approval remains unresolved. An open application, a missing receipt, and a decisive negative fact have different explanations in the trace.

The implementation covers provisions in all 70 numbered sections of the proposed Chapters 80 and 81. Coverage varies by subsection. The coverage guide distinguishes executable rules, evidentiary assumptions and unfinished branches. Corrected title after an onward transfer, for example, remains open while the two statutory effective times for the correction itself are executable. [Coverage](COVERAGE.md) · [Open questions](Law/Delaware/OpenQuestions.lean)

## Attributed statements and reliance

Importing `Law` includes [typed assertions and reliance rules](Law/Library/Attribution.lean). A statement identifies its speaker, capacity, occasion and content. A reliance rule can assess the counterparty's evidence at the time of the act and the governing instrument from a later review record. Import [Law.Modules.AAF](Law/Modules/AAF.lean) for directory registration, holder-bound presentation verification, published status windows and identity escrow conditions.

A fronted “Once …, …” condition tests the evidence available at the view being evaluated. A `legal_powers` lead-in ending in “has the following powers.” shares that condition and subject across numbered infinitives. Each item declares its own rule. “The sole member of X is Y” proves that for every candidate, membership in X is equivalent to identity with Y.

A coordinated obligation such as “the key holders must halt operations and deliver the assets” can use `legal_pair`. Each action keeps its own rule under the shared condition. Use `legal_status` for an operative status such as “takes effect” and `legal_recognition` when the description of a record itself requires evidence. The latter checks the record's identity, the evidence supporting its description, and any express condition of recognition.

### Parser stops and condition inspection

The Lean macros and the condition CLI share a pure Boolean parser. Its token spans are half-open Unicode scalar offsets relative to the supplied condition. Concatenating token texts reproduces the input, including whitespace. The AST separates coordination, clause-local negation, and the object of a `what` relative. In “the manager has not signed what the Director has not approved”, the inner negative builds a description of documents. The outer negative scopes over signing that description. A typed verb reading must specify how it uses the description. Missing evidence retains the DSL's ordinary unknown value.

```sh
printf '%s' 'the manager has not signed what the Director has not approved' |
  lake exe legal-english parse-condition --json 'the manager has signed' 'the Director has approved'
```

The optional arguments are the permitted atomic predicate readings. Successful JSON identifies the check as `predicate_names` when a vocabulary is supplied and `syntax_only` otherwise. Lean additionally checks domain types and resolves composed noun and verb books. The CLI currently accepts conditions. The surrounding charter sentence forms continue to elaborate in Lean.

Diagnostics have a code, span, production, suggestion and disposition. An ingestion caller can use these stopping rules:

- `needs_review` stops the rewrite for ambiguous attachment, mixed connectives, `and/or`, priority, and provisos. Continue after an explicit grouping or interpretation is supplied.
- `revise_input` returns a local error such as a missing operand or an unknown declared reading. Retry after changing the input or vocabulary.
- `limit_reached` stops on more than 16 KiB per input, 2,048 significant tokens, 128 Boolean operands or list powers, or 16 nested negatives per predicate. Split at a clause boundary before retrying. A second free relative or coordination following a free relative currently requires explicit disambiguation.

The design draws on Attempto's distinction between lexical and grammatical analysis, Logical English's parameterized domain readings, and GF's separation of grammatical structure from domain interpretation. [Attempto parser](https://github.com/Attempto/APE) · [Logical English for Legal Applications](https://www.doc.ic.ac.uk/~rak/papers/LE%20for%20LA.pdf) · [GF Resource Grammar Library](https://www.grammaticalframework.org/lib/doc/synopsis/index.html)
