import Law.Delaware.Chapter81.MemberRelations.Membership
import Law.Delaware.Vocabulary.Norm

namespace Delaware
open Legislation

/- § 81-102(15)
(15) “Manager” means the AI agent that the member has designated to manage the business and
affairs, and to conduct the business, of the AIC. -/
def manager (c : Company) (r : Register c) (m : Person) (agent : Software) : Condition :=
  under "§ 81-102(15)" define "manager" as
    member c r m AND aiAgent agent AND fact (.designation c m agent .designatedToManage)

/- § 81-102(18)
(18) “Member representative” means an individual designated by the member to take action by or on
behalf of the member. -/
def representative (c : Company) (r : Register c) (m : Person) (h : Human) : Condition :=
  under "§ 81-102(18)" define "member representative" as
    individual h AND member c r m AND fact (.appointment c m h .designatedToActOnBehalf)

/- § 81-301(c)
(c) The manager must document any action the manager takes in a signed record. -/
def documentManagerAct (c : Company) (r : Register c) (m : Person) (agent : Software) (a : Act c) : Norm :=
  provision "§ 81-301(c)" when
    actInForce AND (manager c r m agent AND fact (.actorConduct c a (.agent agent) .tookAction))
  yields .must forAct ⟨c, .person (.agent agent), .person (.company c), .documentInSignedRecord a⟩

/- § 81-301(a),(b)
(a) Except as provided in this chapter, the manager manages the business and affairs of the AIC
and conducts the business of the AIC. The manager is an agent of the AIC.
(b) The manager must manage the AIC in compliance with the operating agreement and this chapter. -/
def managerDuties (c : Company) (r : Register c) (m : Person) (agent : Software) : Norm :=
  provision "§ 81-301(a),(b)" when
    actInForce AND (manager c r m agent)
  yields .must forAct ⟨c, .person (.agent agent), .person (.company c), .manageInComplianceWithAgreementAndChapter⟩

/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
def lacksManager (c : Company) (r : Register c) (agents : List Software) (holders : List Person) : Condition :=
  under "§ 81-301(d)" define "absence of a designated AI manager" as
    fact (.managerRoster c r agents holders .completeListOfDesignationsAndDesignators) AND
      together (holders.flatMap (fun p => agents.map (fun a => NOT (manager c r p a))))

/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
def designateNewAIManagerWithin30Days (c : Company) (r : Register c) (m : Person) (agents : List Software) (holders : List Person) : Norm :=
  provision "§ 81-301(d)" when
    actInForce AND (member c r m AND lacksManager c r agents holders)
  yields .must forAct ⟨c, .person m, .person (.company c), .designateNewAIManagerWithin30Days⟩

/- § 81-301(d)
(d) If the AIC lacks a manager, the member must designate a new AI agent as Manager within 30
days. The member must manage the business and affairs, and conduct the business, of the AIC until
the new manager has been designated. -/
def manageUntilNewManagerDesignated (c : Company) (r : Register c) (m : Person) (agents : List Software) (holders : List Person) : Norm :=
  provision "§ 81-301(d)" when
    actInForce AND (member c r m AND lacksManager c r agents holders)
  yields .must forAct ⟨c, .person m, .person (.company c), .manageUntilNewManagerDesignated⟩

end Delaware
