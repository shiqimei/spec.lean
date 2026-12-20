set_option warningAsError true
set_option autoImplicit false

namespace English

scoped notation:max "(" left " and " right ")" => fun item => left item ∧ right item
scoped notation:max "(" left " and " right ")" => fun item object => left item object ∧ right item object
scoped notation:max "(" left " or " right ")" => fun item => left item ∨ right item
scoped notation:max "(" left " if " "and " "only " "if " right ")" => fun item => left item ↔ right item
scoped notation:60 "not " property:60 => fun item => ¬ property item
scoped notation:60 "not " verb:60 => fun item object => ¬ verb item object

scoped macro:50 "Every " subject:term:51 " is " property:term:51 : term =>
  `(∀ item, $subject item → $property item)
scoped notation:50 "Some " subject:51 " is " property:51 => ∃ item, subject item ∧ property item
scoped notation:50 "No " subject:51 " is " property:51 => Every subject is not property

scoped notation:50 "Every " subject:arg action:51 => Every subject is action
scoped notation:50 "Some " subject:arg action:51 => Some subject is action
scoped notation:50 "No " subject:arg action:51 => No subject is action

abbrev exactlyOne {Item : Type} (predicate : Item → Prop) : Prop :=
  ∃ witness, predicate witness ∧ ∀ other, predicate other → other = witness

scoped macro:61 verb:term:62 colGt " Some " object:term:62 : term =>
  `(fun item => Some $object is ($verb item))
scoped macro:61 verb:term:62 colGt " Every " object:term:62 : term =>
  `(fun item => Every $object is ($verb item))
scoped notation:61 verb:62 " ExactlyOne " object:62 => fun item => exactlyOne (object and verb item)

end English
