import Law.Delaware.Calendar
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
def overseeAndEnforceSandbox (c : Company) : Norm :=
  provision "§ 8002(g)" when
    actInForce AND (sandboxOpen)
  yields .must forAct ⟨c, .committee, .generalAssembly, .overseeAndEnforceSandbox⟩

/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
def recommendUpdatesForConsistencyWithFederalAndStateLaw (c : Company) : Norm :=
  provision "§ 8002(g)" when
    actInForce AND (sandboxOpen)
  yields .must forAct ⟨c, .committee, .generalAssembly, .recommendUpdatesForConsistencyWithFederalAndStateLaw⟩

/- § 8002(g)
(g) The Sandbox Committee shall do all of the following: (1) In consultation with each applicable
agency, approve applicants for the regulatory sandbox and oversee and enforce the regulatory
sandbox. (2) Make recommendations to the General Assembly related to necessary updates to terms
or definitions of terms in the law of this State related to artificial intelligence to ensure the
terms and definitions of terms remain consistent with federal law and within the law of this
State. (3) Take any other action required under this chapter. -/
def performOtherActionsRequiredByChapter (c : Company) : Norm :=
  provision "§ 8002(g)" when
    actInForce AND (sandboxOpen)
  yields .must forAct ⟨c, .committee, .generalAssembly, .performOtherActionsRequiredByChapter⟩

/- § 8002(h)
(h)(1) Except as provided under paragraph (h)(2) of this section, a member of the Sandbox
Committee, or individual attending a meeting of the Sandbox Committee as a designee of a member,
shall maintain the confidentiality of a record provided to or obtained by the Sandbox Committee
under this chapter. (2) An individual attending a meeting of the Sandbox Committee as a designee
of a member may share a record or the contents of a record with the member who designated the
individual. -/
def committeeConfidentiality (c : Company) (rec : FileRecord c) (p designatedBy : Human) : Norm :=
  provision "§ 8002(h)" when
    actInForce AND (fact (.committeeRecord c rec p designatedBy .memberOrAttendingDesignee) AND
      fact (.committeeRecord c rec p designatedBy .receivedByCommitteeUnderChapter) AND
      NOT (fact (.committeeRecord c rec p designatedBy .validWrittenDesignation) AND
      fact (.committeeRecord c rec p designatedBy .disclosureOnlyToDesignator)))
  yields .must forAct ⟨c, .person (.individual p), .committee, .keepCommitteeRecordConfidential rec⟩

end Delaware
