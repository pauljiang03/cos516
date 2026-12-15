import Agent.FlashAttention.Helper.Integer6
--- AGENT
namespace FA
open Instr TA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def sw (t : Nat) := ((b t <<< 4) &&& 2032) ^^^ (b t &&& 112)
def slot (t d : Nat) := sw t + b (d*2048)

structure Q (α : Type) where
  p : List α
  g : List (List α)
  deriving BEq, ReflBEq, LawfulBEq
namespace Q
variable {α β : Type}
def map (f : α → β) (q : Q α) : Q β := ⟨q.p.map f, q.g.map (List.map f)⟩
def add (q : Q α) (d : α) : Q α := ⟨q.p ++ [d],q.g⟩
def commit (q : Q α) : Q α := ⟨[],q.g ++ [q.p]⟩
def wait (q : Q α) (n : Nat) : Q α := ⟨q.p,q.g.drop (q.g.length - n)⟩
def done (q : Q α) (n : Nat) := (q.g.take (q.g.length - n)).flatten
def all (q : Q α) := q.g.flatten ++ q.p
end Q

def aq (a : AsyncState) : Q (BitVec 32) := (Q.mk a.pending a.groups).map AsyncCopy.dst

theorem aq_all (a : AsyncState) :
    (aq a).all = (a.groups.flatten ++ a.pending).map AsyncCopy.dst := by
  simp [aq,Q.map,Q.all,List.map_flatten]
theorem aq_done (a : AsyncState) (n : Nat) :
    (aq a).done n = (a.done n).map AsyncCopy.dst := by
  simp [aq,Q.done,Q.map,AsyncState.done,List.map_take,List.map_flatten]
theorem aq_open (a : AsyncState) (cp : AsyncCopy) (j : Nat) (h : (cp,j) ∈ a.open) : cp.dst ∈ (aq a).all := by
  rw [aq_all]; apply List.mem_map_of_mem
  have ha := List.mem_map_of_mem (f := Prod.fst) h
  simpa [AsyncState.open] using ha

theorem map_all {α β : Type} (f : α → β) (q : Q α) :
    (q.map f).all = q.all.map f := by simp [Q.map,Q.all,List.map_flatten]
theorem map_done {α β : Type} (f : α → β) (q : Q α) (n : Nat) :
    (q.map f).done n = (q.done n).map f := by simp [Q.map,Q.done,List.map_take,List.map_flatten]

def part (u i : Nat) := (List.range i).map (fun x => u+x)
def bank (j : Nat) := [part (8*j) 8,part (16+8*j) 8]
def full (j : Nat) : Q Nat := ⟨[],bank j ++ bank (1-j)⟩
def seqQ (a j : Nat) : Q Nat :=
  if a ≤ 174 then ⟨part 0 ((a-158)/2),[]⟩
  else if a ≤ 191 then ⟨part 16 ((a-175)/2),[part 0 8]⟩
  else if a ≤ 252 then ⟨part 8 ((a-236)/2),bank 0⟩
  else if a ≤ 269 then ⟨part 24 ((a-253)/2),bank 0 ++ [part 8 8]⟩
  else if a ≤ 905 then full j
  else if a ≤ 1630 then ⟨part (8*j) ((a-1614)/2),bank (1-j)⟩
  else if a ≤ 1647 then ⟨part (16+8*j) ((a-1631)/2),bank (1-j) ++ [part (8*j) 8]⟩
  else if a ≤ 1865 then full j
  else ⟨[],[]⟩

def idx (a : Nat) (s : State) := tick 1647 a (cnt s).toNat % 2

def mark (a j : Nat) : Nat :=
  if a ≤ 174 then (a-159)/2
  else if a ≤ 191 then 16 + (a-176)/2
  else if a ≤ 252 then 8 + (a-237)/2
  else if a ≤ 269 then 24 + (a-254)/2
  else if a ≤ 1630 then 8*j + (a-1615)/2
  else 16 + 8*j + (a-1632)/2

def nextQ (a j : Nat) (i : Instr) :=
  let q := seqQ a j
  match i with
  | .cp_async_cg_shared_global _ _ _ => q.add (mark a j)
  | .cp_async_commit_group => q.commit
  | .cp_async_wait_group n => q.wait n
  | _ => q

def nextIdx (a j : Nat) := if a = 1647 then 1-j else j
def queCheck (a : Nat) (i : Instr) : Bool :=
  let good := fun j => (seqQ (a+1) (nextIdx a j) == nextQ a j i)
  good 0 && (a < 656 || good 1)

theorem queChecks : allIdx queCheck 0 flashAttention = true := by decide +kernel

variable {c : Ctx} {a : Nat} {s : State}
theorem idx_next (r : Reach c a s) {i : Instr} (hk : flashAttention[a]? = some i)
    (hc : i.control s.warp = some .next ∨ i.control s.warp = some .sync) :
    idx (a+1) (step c.ar i s) = nextIdx a (idx a s) := by
  by_cases he : a = 1647
  · subst a
    have h : flashAttention[1647]? = some cp_async_commit_group := rfl
    rw [h] at hk;cases hk
    have he : cnt (step c.ar cp_async_commit_group s) = cnt s := rfl
    simp [idx,nextIdx,he,tick];omega
  · simp [idx,nextIdx,he,tick_next _ (by decide) he r hk hc]

def asyncOp : Instr → Bool
  | .cp_async_cg_shared_global _ _ _ | .cp_async_commit_group | .cp_async_wait_group _ => true
  | .guard _ (.bra _) | .guard_not _ (.bra _) => false
  | .guard _ _ | .guard_not _ _ => true
  | _ => false

theorem no_async (ar : Arith) (i : Instr) (s : State) (h : asyncOp i = false) :
    (step ar i s).async = s.async := by
  cases i
  case guard p i => cases i <;> simp [asyncOp] at h <;> rfl
  case guard_not p i => cases i <;> simp [asyncOp] at h <;> rfl
  all_goals simp [asyncOp] at h <;> simp only [step, stepActive, (Model.stepStores_rest ar _ _ s).2.1]

theorem nextQ_step (ar : Arith) (s : State) (a j t : Nat) (i : Instr) (l : Fin 32)
    (h : aq (s.async l) = (seqQ a j).map (slot t))
    (hd : ∀ d src z, i = cp_async_cg_shared_global d src z → d.read (s.warp l).r32 = slot t (mark a j))
    (hg : ∀ p k, (i = Instr.guard p k ∨ i = guard_not p k) → ∃ l, k = bra l) :
    aq ((step ar i s).async l) = (nextQ a j i).map (slot t) := by
  cases i
  case cp_async_cg_shared_global d src z =>
    have ee : aq ((step ar (cp_async_cg_shared_global d src z) s).async l) =
        (aq (s.async l)).add (slot t (mark a j)) := by
      simp [step,stepActive,onActive,aq,Q.map,Q.add,AsyncState.add,startCopy,hd d src z rfl]
    rw [ee,h];simp [nextQ,Q.map,Q.add]
  case cp_async_commit_group =>
    have ee : aq ((step ar cp_async_commit_group s).async l) = (aq (s.async l)).commit := by
      simp [step,stepActive,onActive,aq,Q.map,Q.commit,AsyncState.commit]
    rw [ee,h];simp [nextQ,Q.map,Q.commit]
  case cp_async_wait_group n =>
    have ee : aq ((step ar (cp_async_wait_group n) s).async l) = (aq (s.async l)).wait n := by
      simp [step,stepActive,onActive,aq,Q.map,Q.wait,AsyncState.wait,List.map_drop]
    rw [ee,h];simp [nextQ,Q.map,Q.wait,List.map_drop]
  case guard p k => obtain ⟨l,rfl⟩ := hg p k (.inl rfl);exact h
  case guard_not p k => obtain ⟨l,rfl⟩ := hg p k (.inr rfl);exact h
  all_goals rw [no_async _ _ _ rfl];exact h
end FA
--- AGENT
