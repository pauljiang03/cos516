import Agent.FlashAttention.Helper.Open
import Agent.FlashAttention.Helper.Fits
import Agent.FlashAttention.Helper.Equal
--- AGENT
namespace FA
open TA Instr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def redAt (a : Nat) := [1145,1149,1517,1521].contains a

def Dyn (i : Instr) (s : State) (l : Fin 32) : Prop :=
  match i with
  | .cp_async_cg_shared_global _ _ z => (z.read (s.warp l).r32).toNat ≤ 16
  | .rem_s32 _ _ z | .div_s32 _ _ z => z.read (s.warp l).r32 ≠ 0
  | _ => True

def GoodAcc (c : Ctx) (e : Nat) (l : Fin 32) (a : Access) (red : Bool) :=
  (a.range.isGlobal = true ∧ GOK c l a) ∨ (a.range.isGlobal = false ∧ Shared c e l a red)

def Local (c : Ctx) (L : Launch) (e : Nat) (s : State) (i : Instr) (red : Bool) :=
  (∀ l, Dyn i s l ∧ ∀ a, a ∈ i.accesses c.ar s l →
    a.safe L ∧ GoodAcc c e l a red ∧
    ∀ d, d ∈ (aq (s.async l)).all → d ∈ (aq ((step c.ar i s).async l)).all →
      ¬a.range.overlap (Range.shared d 16)) ∧
  (red = true → ∀ l m : Fin 32, l.val/4 = m.val/4 → ∀ a b,
    a ∈ i.accesses c.ar s l → b ∈ i.accesses c.ar s m →
    a.kind = .store ∧ b.kind = .store ∧ a.data = b.data)

abbrev Site (c : Ctx) (gx gy a : Nat) (s : State) (i : Instr) :=
  Local c (flashRule.launch gx gy 108 c.p) (epoch a s) s i (redAt a)

variable {c : Ctx} {gx gy a : Nat} {s : State}
def GlobalAccess (c : Ctx) (gx gy : Nat) (l : Fin 32) (x : Access) :=
  x.safe (flashRule.launch gx gy 108 c.p) ∧ x.range.isGlobal = true ∧ GOK c l x

theorem global_ok (h : Bound c gx gy) (l : Fin 32) (x : Access) (d : BitVec 64) (i n : Nat)
    (hi : i ≤ 3) (hd : AtG c i (tid c.w l) d)
    (hr : x.range = .global d n) (hn : n ≤ 16) (hal : x.align = 16)
    (hw : x.write = true ↔ i = 3) (hs : i = 3 → x.kind = .store) :
    GlobalAccess c gx gy l x := by
  have hh : GOK c l x := ⟨i,d,n,hi,hd,hr,hn,hal,hw,hs⟩
  exact ⟨g_safe h hh,by rw [hr];rfl,hh⟩

theorem g_alone {i : Instr} (h : redAt a = false) (hd : ∀ l, Dyn i s l)
    (hx : ∀ l x, x ∈ i.accesses c.ar s l → GlobalAccess c gx gy l x) :
    Site c gx gy a s i := by
  refine ⟨fun l => ⟨hd l,fun x h' => ?_⟩, by simp [h]⟩
  obtain ⟨hs,hg,hx'⟩ := hx l x h'
  refine ⟨hs,.inl ⟨hg,hx'⟩,?_⟩
  intro d _ _ ho
  cases hr : x.range <;> simp [hr,Range.isGlobal,Range.overlap,Range.hasShared,Range.hasGlobal] at hg ho

theorem scratch (r : Reach c a s) (ha : a ≤ 1866) (l : Fin 32) (x : Access) (d : BitVec 32) (n : Nat)
    (he : x.range = .shared d n) (hal : x.align = n) (hk : x.kind ≠ .copyLoad)
    (hr : redAt a = true ↔ redPhase (code (phaseAt a)))
    (hf : Fits (code (phaseAt a)) (bankOf (cnt s).toNat (phaseAt a)) (tid c.w l) d.toNat n x.write)
    (hu : 65536 ≤ d.toNat ∨ loadPhase (code (phaseAt a))) :
    x.safe (flashRule.launch gx gy 108 c.p) ∧ GoodAcc c (epoch a s) l x (redAt a) ∧
      ∀ y, y ∈ (aq (s.async l)).all → ¬x.range.overlap (Range.shared y 16) := by
  have hs := stamp_at r ha
  refine ⟨?_,.inr ⟨by rw [he];rfl,_,_,_,_,hs,he,hk,hf,hr⟩,?_⟩
  · unfold Access.safe; rw [he,hal];exact ⟨hf.1,hf.2.2.1⟩
  · intro y hy ho
    obtain ⟨hy1,hy2,_,hy4⟩ := opened r l hy
    rw [he] at ho
    obtain ⟨hd,_,hb,hh⟩ := hf
    have := overlap_shared ho (by omega) (by omega)
    rcases hu with hu|hu
    · omega
    rcases hh with ⟨_,rfl,hh⟩|⟨_,_⟩
    · rw [show d.toNat = y.toNat by omega] at hh
      rcases hh with ⟨he,_⟩|⟨_,he,_⟩
      · unfold loadPhase at hu;omega
      · exact hy4 _ _ hs hu he
    · omega

theorem top_or_read {r j t x n : Nat} {w : Bool} (hf : Fits r j t x n w)
    (ho : r = 0 → 65536 ≤ x) :
    65536 ≤ x ∨ loadPhase r := by
  rcases hf.2.2.2 with ⟨_,_,⟨h,_⟩|⟨h,_⟩⟩|⟨h,_⟩
  · exact .inl (ho h)
  · exact .inr h
  · exact .inl h

theorem shared_site (r : Reach c a s) (ha : a ≤ 1866) (i : Instr)
    (hd : ∀ l, Dyn i s l) (hr : redAt a = true ↔ redPhase (code (phaseAt a)))
    (hf : ∀ l x, x ∈ i.accesses c.ar s l → ∃ d n, x.range = .shared d n ∧ x.align = n ∧
      x.kind ≠ .copyLoad ∧ Fits (code (phaseAt a)) (bankOf (cnt s).toNat (phaseAt a)) (tid c.w l) d.toNat n x.write ∧
      (code (phaseAt a) = 0 → 65536 ≤ d.toNat))
    (hv : redAt a = true → ∀ l m : Fin 32, l.val/4 = m.val/4 → ∀ x y,
      x ∈ i.accesses c.ar s l → y ∈ i.accesses c.ar s m →
      x.kind = .store ∧ y.kind = .store ∧ x.data = y.data) :
    Site c gx gy a s i := by
  refine ⟨fun l => ⟨hd l,fun x h => ?_⟩,hv⟩
  obtain ⟨d,n,he,hal,hk,hf',ho⟩ := hf l x h
  obtain ⟨hs,hg,hn⟩ := scratch (gx:=gx) (gy:=gy) r ha l x d n he hal hk hr hf' (top_or_read hf' ho)
  exact ⟨hs,hg,fun y hy _ => hn y hy⟩

theorem matrix_mem (addr : Addr 32) (s : State) (x : Access) (h : x ∈ ldmatrixAccesses addr s) :
    ∃ l, x = s.load (.shared (addr.read (s.warp l).r32) 16) 16 := by
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨Fin.ofNat 32 (8*k+i),rfl⟩

theorem read_fits {r j t t' x n : Nat} (hf : Fits r j t x n false)
    (h : loadPhase r ∨ (r ≠ 1 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 15 ∧ ¬redPhase r ∧ 65536 ≤ x))
    (hu : r = 1 → x < 65536) : Fits r j t' x n false := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,?_⟩
  rcases hf.2.2.2 with ⟨h1,h2,h3⟩|⟨h1,h2⟩
  · left;refine ⟨h1,h2,?_⟩
    rcases h3 with ⟨h3,_⟩|h3
    · unfold loadPhase at h;omega
    · exact .inr h3
  · right; refine ⟨h1,?_⟩
    rcases h with h|h
    · unfold loadPhase at h
      have hh : r = 8 := by have := hu;omega
      subst r; rfl
    · simp [topOK,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1]
end FA
--- AGENT
