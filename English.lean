set_option warningAsError true
set_option autoImplicit false

namespace English

scoped notation:max "(" left " and " right ")" => fun item => left item ∧ right item
scoped notation:max "(" left " or " right ")" => fun item => left item ∨ right item
scoped notation:60 "not " property:60 => fun item => ¬ property item

scoped macro:50 "Every " subject:term:51 " is " property:term:51 : term =>
  `(∀ item, $subject item → $property item)
scoped notation:50 "Some " subject:51 " is " property:51 => ∃ item, subject item ∧ property item
scoped notation:50 "No " subject:51 " is " property:51 => Every subject is not property

end English
