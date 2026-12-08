import Law.Delaware.Chapter81.Formation.Certificate

namespace Delaware
open Legislation

/- Draft § 5; § 81-203(c)
Section 5. This Act expires 36 months after this Act’s enactment into law, unless extended by
subsequent action of the General Assembly. -/
def continuedExistenceAfterSunset (c : Company) (f : Formation c) : Condition :=
  under "Draft § 5; § 81-203(c)" define "status of existing AIC after sunset" as
    formed c f AND atLeast .clock actExpiry AND OpenQuestion.term .perpetualAfterExpiry

/- § 8009(c); draft § 5
(c) If a sandbox participant’s test includes offering an innovation that requires ongoing duties,
the sandbox participant must continue to fulfill those duties or arrange for another person to
fulfill those duties after the date the sandbox participant’s regulatory sandbox period ends. -/
def postSunsetPerformance (c : Company) (o : Org) (app : Application c o) : Condition :=
  under "§ 8009(c); draft § 5" define "successor regime for ongoing obligations" as
    fact (.ending c o app .innovationRequiresOngoingDuties) AND atLeast .clock actExpiry AND
      OpenQuestion.term .dutiesAfterExpiry

end Delaware
