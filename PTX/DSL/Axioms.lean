-- execution graph with events of type epsilon and byte locations of type beta
structure Execution (ε β : Type) where
  reads : ε → β → Prop
  writes : ε → β → Prop
  po : ε → ε → Prop -- program order
  sync : ε → ε → Prop -- synchronization order
  rf : β → ε → ε → Prop -- rf b w r if r reads byte b from w
  co : ε → ε → Prop -- coherence order of writes
  value : ε → β → BitVec 8 -- value of the byte read or written by the event

-- e is before f by program order, synchronization or a sequence of the two
inductive Execution.causal {ε β : Type} (x : Execution ε β) : ε → ε → Prop where
  | po {e f : ε} : x.po e f → x.causal e f
  | sync {e f : ε} : x.sync e f → x.causal e f
  | trans {e f g : ε} : x.causal e f → x.causal f g → x.causal e g

-- true if e and f access a common byte and at least one writes to it
def Execution.conflict {ε β : Type} (x : Execution ε β) (e f : ε) : Prop :=
  ∃ b, (x.writes e b ∧ (x.reads f b ∨ x.writes f b)) ∨ (x.reads e b ∧ x.writes f b)

-- true if e and f only write and write the same values to the same bytes
def Execution.equalWrites {ε β : Type} (x : Execution ε β) (e f : ε) : Prop :=
  (∀ b, ¬ x.reads e b ∧ ¬ x.reads f b) ∧ (∀ b, x.writes e b ↔ x.writes f b) ∧
  ∀ b, x.writes e b → x.value e b = x.value f b

-- true if any two different events that conflict are ordered or are equal writes
def Execution.raceFree {ε β : Type} (x : Execution ε β) : Prop :=
  ∀ e f, e ≠ f → x.conflict e f → x.causal e f ∨ x.causal f e ∨ x.equalWrites e f

-- true if some event writes v to byte b and no later event in causal order writes to b
def Execution.final {ε β : Type} (x : Execution ε β) (b : β) (v : BitVec 8) : Prop :=
  ∃ w, x.writes w b ∧ x.value w b = v ∧ ∀ w', x.writes w' b → ¬ x.causal w w'

-- conditions on which write a read can get its value from
structure Execution.consistent {ε β : Type} (x : Execution ε β) : Prop where
  -- w writes the byte that r reads and the two values agree
  source : ∀ b w r, x.rf b w r → x.writes w b ∧ x.reads r b ∧ w ≠ r ∧ x.value w b = x.value r b
  -- writes to the same byte that are in causal order must be in that order in co
  coherence : ∀ b w w', x.writes w b → x.writes w' b → x.causal w w' → x.co w w'
  -- a read cannot get its value from a write that comes after it in causal order
  causalityRead : ∀ b r w, x.causal r w → ¬ x.rf b w r
  -- if w writes b before r reads b, r cannot read b from an earlier write in co
  causalityWrite : ∀ b w r, x.causal w r → x.writes w b → x.reads r b →
    ∀ w', x.co w' w → ¬ x.rf b w' r
