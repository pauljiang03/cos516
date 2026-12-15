--- AGENT
import Agent.Moe2.Helper.RaceGlob
import Agent.Moe2.Helper.RaceMath

/-! moeGemm2 (kernels A and B): what each kind of access site must show, and the step from the
facts about one kernel (`Wire`) to the certificate `RaceLib.Cert`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PL
open RaceLib Instr

open M
variable {exps : Nat}
/-- start state of one lane: `%tid.x`, `%ctaid.x`, no open copy -/
structure LaneCtx (P : Inputs) (p : Nat) (t : Fin 128) (x : ALane) : Prop where
  tid : x.regs.special SpecialReg.tidX = M.tv t
  pid : x.regs.special SpecialReg.ctaidX = BitVec.ofNat 32 p
  pend : x.pend = []
  grps : x.grps = []

/-- what one instruction must show for one lane (thread `t` of block `p`, epoch `E`) -/
structure SiteOK (exps : Nat) (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (i : Instr) (aw : AW)
    (lane : Fin 32) : Prop where
  defd : dynamicDefined i.core aw.state lane
  acc : ∀ a, a ∈ aacc i.core aw lane →
    (a.range.isGlobal = true → M.GOKp exps P p t a) ∧
    (a.range.isGlobal = false → a.kind ≠ AccessKind.copyLoad ∧ M.AllowS nb N t E a) ∧
    a.safe (LP exps P) ∧
    (∀ d, d ∈ (aw lane).dsts → d ∈ (lstep P i (aw lane)).dsts →
      a.range.overlap (Range.shared d 16) → False)

theorem no_gs (q : BitVec 64) (n : Nat) (d : BitVec 32) (m : Nat) :
    ¬ (Range.global q n).overlap (Range.shared d m) := by
  rintro (⟨a, h, _⟩ | ⟨a, _, h⟩) <;> exact h

theorem safe_shared (P : Inputs) (d : BitVec 32) (kind : AccessKind) (al : Nat) (h1 : d.toNat % al = 0)
    (h2 : d.toNat + 16 ≤ 16384) :
    ({ range := Range.shared d 16, kind := kind, data := [], align := al } : Access).safe (LP exps P) :=
  ⟨h1, h2⟩

/-- an instruction with no access and no division -/
theorem none_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (i : Instr) (aw : AW)
    (lane : Fin 32) (h1 : noAcc i.core = true) (h2 : isDiv i.core = false) :
    SiteOK exps P nb N p t E i aw lane :=
  ⟨noAcc_defined _ h1 h2 _ _, fun a ha => by rw [noAcc_aacc _ h1] at ha; cases ha⟩

theorem div_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (d : Reg32) (a : Src32) (r : Reg32) (hne : (aw lane).regs.r32 r ≠ 0) :
    SiteOK exps P nb N p t E (div_s32 d a (.reg r)) aw lane :=
  ⟨hne, fun x hx => by rw [noAcc_aacc _ (by rfl) aw lane] at hx; cases hx⟩

theorem rem_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (d : Reg32) (a : Src32) (r : Reg32) (hne : (aw lane).regs.r32 r ≠ 0) :
    SiteOK exps P nb N p t E (rem_s32 d a (.reg r)) aw lane :=
  ⟨hne, fun x hx => by rw [noAcc_aacc _ (by rfl) aw lane] at hx; cases hx⟩

theorem cp_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (b : Reg32) (o : BitVec 32) (qb : Reg64) (qo : BitVec 64) (z : Reg32)
    (dv : BitVec 32) (sv : BitVec 64) (zv : BitVec 32)
    (hd : (aw lane).regs.r32 b + o = dv) (hs : (aw lane).regs.r64 qb + qo = sv)
    (hz : (aw lane).regs.r32 z = zv) (hsrc : M.SrcOK exps P sv zv)
    (hgood : M.Good nb N t E ((aw lane).dsts ++ [dv])) :
    SiteOK exps P nb N p t E (cp_async_cg_shared_global ⟨b, o⟩ ⟨qb, qo⟩ (.reg z)) aw lane := by
  obtain ⟨hz16, hal, hin⟩ := hsrc
  have nd := List.nodup_append.1 hgood.1
  have hc : M.CopyOK nb N t E dv := hgood.2 dv (List.mem_append_right _ List.mem_cons_self)
  have hb := M.ownCp_bound hc.2.1
  refine ⟨?_, ?_⟩
  · show ((aw lane).regs.r32 z).toNat ≤ 16
    rw [hz]; exact hz16
  · intro a ha
    have ha' : a ∈ ([⟨.copyLoad, Range.global ((aw lane).regs.r64 qb + qo)
          (min ((aw lane).regs.r32 z).toNat 16), 16, []⟩,
        ⟨.copyStore, Range.shared ((aw lane).regs.r32 b + o) 16, 16, []⟩] : List Access) := ha
    rw [hd, hs, hz] at ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · refine ⟨fun _ => Or.inl ⟨rfl, sv, _, rfl, ?_⟩, fun h => Bool.noConfusion (h : true = false),
        ?_, fun d _ _ hov => no_gs _ _ _ _ hov⟩
      · rwa [Nat.min_eq_left hz16]
      · show sv.toNat % 16 = 0 ∧ _
        refine ⟨hal,?_⟩
        simp only [Nat.min_eq_left hz16]
        rcases hin with z0|⟨b,hb,_,lo,hi⟩
        · exact .inl z0
        · exact .inr ⟨b,hb,lo,hi,fun h => Bool.noConfusion h⟩
    · refine ⟨fun h => Bool.noConfusion (h : false = true),
        fun _ => ⟨(by intro h; cases h), dv, by rw [ite_eq_left hc.1] <;> rfl, by rw [ite_eq_left hc.1];exact hb.2, Or.inl ⟨hc.1, Or.inr ⟨hc.2.1, hc.2.2⟩⟩⟩,
        safe_shared (exps := exps) P _ .copyStore _ hb.1 hb.2, ?_⟩
      intro d hd1 _ hov
      have hcd : M.CopyOK nb N t E d := hgood.2 d (List.mem_append_left _ hd1)
      have e := M.copy_own hcd.2.1 hc.2.1 hov
      exact nd.2.2 d hd1 dv List.mem_cons_self e.symm

/-- a read site in the tiles of stage `s` -/
theorem rd_core (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (i : Instr) (aw : AW)
    (lane : Fin 32) (s : Nat) (hrs : M.RS nb E s) (hE : E < nb * N + 2)
    (hdef : dynamicDefined i.core aw.state lane) (_hl : (lstep P i (aw lane)).dsts = (aw lane).dsts)
    (hacc : ∀ a, a ∈ aacc i.core aw lane →
      ∃ d, a = ⟨.load, .shared d 16, 16, []⟩ ∧ M.RdOK s d)
    (hgood : M.Good nb N t E (aw lane).dsts) : SiteOK exps P nb N p t E i aw lane := by
  refine ⟨hdef, ?_⟩
  intro a ha
  obtain ⟨d, rfl, h16, hreg⟩ := hacc a ha
  have hb : d.toNat + 16 ≤ 16384 := by obtain ⟨h4, h | h⟩ := hreg <;> omega
  refine ⟨fun h => Bool.noConfusion (h : false = true),
    fun _ => ⟨(by intro h; cases h), d, by rw [ite_eq_left hE] <;> rfl, by rw [ite_eq_left hE];exact hb, Or.inl ⟨hE, Or.inl ⟨rfl, s, hrs, hreg⟩⟩⟩,
    safe_shared (exps := exps) P _ .load _ h16 hb, ?_⟩
  intro d' hd1 _ hov
  exact M.copy_rd nb N (hgood.2 d' hd1) hrs hreg hov

theorem ldm_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (dst : Vector Reg32 4) (b : Reg32) (o : BitVec 32) (s : Nat) (hrs : M.RS nb E s)
    (hE : E < nb * N + 2) (hrd : ∀ l : Fin 32, M.RdOK s ((aw l).regs.r32 b + o))
    (hgood : M.Good nb N t E (aw lane).dsts) :
    SiteOK exps P nb N p t E (ldmatrix_sync_aligned_m8n8_x4_shared_b16 dst ⟨b, o⟩) aw lane := by
  refine rd_core P nb N p t E _ aw lane s hrs hE trivial rfl ?_ hgood
  intro a ha
  obtain ⟨l, rfl⟩ := ldm_mem ⟨b, o⟩ aw.regs a ha
  exact ⟨_, rfl, hrd l⟩

theorem ldmt_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (dst : Vector Reg32 4) (b : Reg32) (o : BitVec 32) (s : Nat) (hrs : M.RS nb E s)
    (hE : E < nb * N + 2) (hrd : ∀ l : Fin 32, M.RdOK s ((aw l).regs.r32 b + o))
    (hgood : M.Good nb N t E (aw lane).dsts) :
    SiteOK exps P nb N p t E (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 dst ⟨b, o⟩) aw lane := by
  refine rd_core P nb N p t E _ aw lane s hrs hE trivial rfl ?_ hgood
  intro a ha
  obtain ⟨l, rfl⟩ := ldm_mem ⟨b, o⟩ aw.regs a ha
  exact ⟨_, rfl, hrd l⟩

theorem wait_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (n : Nat) (hgood : M.Good nb N t E (aw lane).dsts) :
    SiteOK exps P nb N p t E (cp_async_wait_group n) aw lane := by
  refine ⟨trivial, ?_⟩
  intro a ha
  have ha' : a ∈ (((aw lane).grps.take ((aw lane).grps.length - n)).flatten).map
      (fun d => Access.store (Range.shared d 16) 1 []) := ha
  rw [List.mem_map] at ha'
  obtain ⟨c, hc, rfl⟩ := ha'
  have hcd : c ∈ (aw lane).dsts := by
    obtain ⟨g, hg, hcg⟩ := List.mem_flatten.1 hc
    exact List.mem_append_left _ (List.mem_flatten.2 ⟨g, List.mem_of_mem_take hg, hcg⟩)
  have hk := hgood.2 c hcd
  have hb := M.ownCp_bound hk.2.1
  refine ⟨fun h => Bool.noConfusion (h : false = true),
    fun _ => ⟨(by intro h; cases h), c, by rw [ite_eq_left hk.1] <;> rfl, by rw [ite_eq_left hk.1];exact hb.2, Or.inl ⟨hk.1, Or.inr ⟨hk.2.1, hk.2.2⟩⟩⟩,
    safe_shared (exps := exps) P _ .store _ (Nat.mod_one _) hb.2, ?_⟩
  intro d hd1 hd2 hov
  have hkd := hgood.2 d hd1
  have e := M.copy_own hkd.2.1 hk.2.1 hov
  exact wait_done_ne P n (aw lane) hgood.1 c d hc hd2 e

theorem st_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (b : Reg32) (o : BitVec 32) (src : Vector Reg32 2) (hE : E = nb * N + 2)
    (hd : (aw lane).regs.r32 b + o ∈ M.stSlots t) (hnil : (aw lane).dsts = []) :
    SiteOK exps P nb N p t E (st_shared_v2_b32 ⟨b, o⟩ src) aw lane := by
  have hb := M.st_safe t _ hd
  refine ⟨trivial, ?_⟩
  intro a ha
  have ha' : a ∈ ([Access.store (Range.shared ((aw lane).regs.r32 b + o) 8) 8 []] : List Access) := ha
  have e := List.mem_singleton.1 ha'
  subst e
  exact ⟨fun h => Bool.noConfusion (h : false = true),
    fun _ => ⟨(by intro h; cases h), (aw lane).regs.r32 b + o, by rw [ite_eq_right (by omega)] <;> rfl, by rw [ite_eq_right (by omega)];exact hb.2, Or.inr (Or.inl ⟨hE, hd⟩)⟩,
    ⟨hb.1,hb.2⟩, fun d hd1 => by rw [hnil] at hd1; cases hd1⟩

theorem ld_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW) (lane : Fin 32)
    (dst : Vector Reg32 2) (b : Reg32) (o : BitVec 32) (hE : nb * N + 2 < E)
    (hd : (aw lane).regs.r32 b + o ∈ M.ldSlots t) (_hnd : dst.toList.Nodup)
    (hnil : (aw lane).dsts = []) :
    SiteOK exps P nb N p t E (ld_shared_v2_b32 dst ⟨b, o⟩) aw lane := by
  have hb := M.ld_ok t _ hd
  refine ⟨trivial, ?_⟩
  intro a ha
  have ha' : a ∈ ([⟨.load, .shared ((aw lane).regs.r32 b + o) 8, 8, []⟩] : List Access) := ha
  have e := List.mem_singleton.1 ha'
  subst e
  exact ⟨fun h => Bool.noConfusion (h : false = true),
    fun _ => ⟨(by intro h; cases h), (aw lane).regs.r32 b + o, by rw [ite_eq_right (by omega)] <;> rfl, by rw [ite_eq_right (by omega)];exact hb.2, Or.inr (Or.inr ⟨hE, rfl⟩)⟩,
    ⟨hb.1,hb.2⟩, fun d hd1 => by rw [hnil] at hd1; cases hd1⟩

theorem stg_site (P : Inputs) (hP : M.PR exps P) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW)
    (lane : Fin 32) (g : PredReg) (qb : Reg64) (qo : BitVec 64) (src : Vector Reg32 4) (i4 : Nat)
    (qv : BitVec 64) (hq : (aw lane).regs.r64 qb + qo = qv) (hst : M.StC P p t i4 qv) :
    SiteOK exps P nb N p t E (Instr.guard g (st_global_v4_b32 ⟨qb, qo⟩ src)) aw lane := by
  have sf := M.stC_safe P hP p t i4 qv hst
  refine ⟨trivial, ?_⟩
  intro a ha
  have ha' : a ∈ ([Access.store (Range.global ((aw lane).regs.r64 qb + qo) 16) 16 []] : List Access) := ha
  rw [hq] at ha'
  have e := List.mem_singleton.1 ha'
  subst e
  refine ⟨fun _ => Or.inr ⟨rfl, (by intro h; cases h), qv, i4, rfl, hst⟩, fun h => Bool.noConfusion (h : true = false),
    ?_, fun d _ _ hov => no_gs _ _ _ _ hov⟩
  show qv.toNat % 16 = 0 ∧ ((16 : Nat) = 0 ∨ ∃ b, b ∈ (LP exps P).buffers ∧ b.addr.toNat ≤ qv.toNat ∧
    qv.toNat + 16 ≤ b.addr.toNat + b.size ∧ (true = true → b.write = true))
  exact ⟨sf.1, Or.inr ⟨_, memC exps P, sf.2.1, sf.2.2, fun _ => rfl⟩⟩


theorem meta_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW)
    (lane : Fin 32) (d : Reg32) (b : Reg64) (q : BitVec 64)
    (hq : (aw lane).regs.r64 b = q) (hs : LoadOK exps P q 4) :
    SiteOK exps P nb N p t E (ld_global_b32 d ⟨b,0⟩) aw lane := by
  refine ⟨trivial, ?_⟩
  intro a ha
  have hx : a ∈ ([⟨.load,.global ((aw lane).regs.r64 b + 0#64) 4,4,[]⟩] : List Access) := ha
  rw [hq,BitVec.add_zero,List.mem_singleton] at hx
  subst a
  refine ⟨fun _ => .inl ⟨rfl,_,_,rfl,hs.2⟩,fun h => Bool.noConfusion (h : true = false),
    ⟨hs.1,?_⟩,fun d _ _ hov => no_gs _ _ _ _ hov⟩
  rcases hs.2 with hz|⟨b,hb,_,lo,hi⟩
  · cases hz
  · exact .inr ⟨b,hb,lo,hi,fun h => Bool.noConfusion h⟩

theorem weight_site (P : Inputs) (nb N p : Nat) (t : Fin 128) (E : Nat) (aw : AW)
    (lane : Fin 32) (g : PredReg) (d : Reg16) (b : Reg64) (q : BitVec 64)
    (hq : (aw lane).regs.r64 b = q) (hs : LoadOK exps P q 2) :
    SiteOK exps P nb N p t E (Instr.guard g (ld_global_b16 d ⟨b,0⟩)) aw lane := by
  refine ⟨trivial, ?_⟩
  intro a ha
  have hx : a ∈ ([⟨.load,.global ((aw lane).regs.r64 b + 0#64) 2,2,[]⟩] : List Access) := ha
  rw [hq,BitVec.add_zero,List.mem_singleton] at hx
  subst a
  refine ⟨fun _ => .inl ⟨rfl,_,_,rfl,hs.2⟩,fun h => Bool.noConfusion (h : true = false),
    ⟨hs.1,?_⟩,fun d _ _ hov => no_gs _ _ _ _ hov⟩
  rcases hs.2 with hz|⟨b,hb,_,lo,hi⟩
  · cases hz
  · exact .inr ⟨b,hb,lo,hi,fun h => Bool.noConfusion h⟩

/-- the guard of an active lane is true -/
theorem guard_lane (g : PredReg) (i : Instr) (hi : notGuard i = true) (w : WarpState) (lane : Fin 32)
    (h : (Instr.guard g i).lanes w (fun _ => true) lane = true) : (w lane).pred g = true := by
  cases i <;> first | simpa [Instr.lanes] using h | simp [notGuard] at hi

/-! ### from the facts about one kernel to the certificate -/

/-- the facts about one kernel (generated for kernel A and for kernel B by racegen.py).
`st P p x j pc`: abstract state of a lane that started in `x`, in iteration `j`, before instruction
`pc`. `pcOK P p j pc`: this (j, pc) can occur when the loop has `N` iterations. `ep P p j pc`: number of
barriers that the warp has passed. -/
structure Wire (exps : Nat) (K : List Instr) (nb : Nat) where
  D : Reg32 → Bool
  okK : ∀ (pc : Nat) (i : Instr), K[pc]? = some i → ok D i = true
  st : Inputs → Nat → ALane → Nat → Nat → ALane
  pcOK : Inputs → Nat → Nat → Nat → Prop
  ep : Inputs → Nat → Nat → Nat → Nat
  st_init : ∀ (P : Inputs) (p : Nat) (x : ALane), st P p x 0 0 = x
  ok_init : ∀ (P : Inputs) (p : Nat), pcOK P p 0 0
  ep_init : ∀ (P : Inputs) (p : Nat), ep P p 0 0 = 0
  next : ∀ (P : Inputs) (_ : M.PR exps P) (p : Nat) (_ : p < M.gm P * M.gn P) (t : Fin 128) (x : ALane)
    (_ : LaneCtx P p t x) (j pc : Nat) (i : Instr) (w : WarpState) (l0 : Fin 32),
    w l0 = (st P p x j pc).regs → pcOK P p j pc → K[pc]? = some i →
    i.control w = some Control.next →
    pcOK P p j (pc + 1) ∧ ep P p j (pc + 1) = ep P p j pc ∧
      ∀ y : ALane, st P p y j (pc + 1) = lstep P i (st P p y j pc)
  jump : ∀ (P : Inputs) (_ : M.PR exps P) (p : Nat) (_ : p < M.gm P * M.gn P) (t : Fin 128) (x : ALane)
    (_ : LaneCtx P p t x) (j pc : Nat) (i : Instr) (w : WarpState) (l0 : Fin 32) (tl : Label)
    (pc' : Nat), w l0 = (st P p x j pc).regs → pcOK P p j pc → K[pc]? = some i →
    i.control w = some (Control.jump tl) → findLabel K tl = some pc' →
    ∃ j', pcOK P p j' pc' ∧ ep P p j' pc' = ep P p j pc ∧ ∀ y : ALane, st P p y j' pc' = st P p y j pc
  pass : ∀ (P : Inputs) (p j pc : Nat) (i : Instr), pcOK P p j pc → K[pc]? = some i →
    isBar i = true →
    pcOK P p j (pc + 1) ∧ ep P p j (pc + 1) = ep P p j pc + 1 ∧ ∀ y : ALane, st P p y j (pc + 1) = st P p y j pc
  fin : ∀ (P : Inputs) (_ : M.PR exps P) (p j pc j' pc' : Nat) (i i' : Instr), pcOK P p j pc → pcOK P p j' pc' →
    ep P p j pc = ep P p j' pc' → K[pc]? = some i → K[pc']? = some i' → isRet i = true →
    isBar i' = true → False
  distinct : ∀ (pc : Nat) (i : Instr), K[pc]? = some i → i.core.distinctDests = true
  barUnique : ∀ (P : Inputs) (_ : M.PR exps P) (p j pc j' pc' : Nat) (i i' : Instr), pcOK P p j pc → pcOK P p j' pc' →
    ep P p j pc = ep P p j' pc' → K[pc]? = some i → K[pc']? = some i' → isBar i = true →
    isBar i' = true → pc = pc'
  retNil : ∀ (P : Inputs) (_ : M.PR exps P) (p j pc : Nat) (i : Instr), pcOK P p j pc → K[pc]? = some i → isRet i = true →
    ∀ (t : Fin 128) (x : ALane), LaneCtx P p t x → (st P p x j pc).dsts = []
  copies : ∀ (P : Inputs) (_ : M.PR exps P) (p : Nat) (t : Fin 128) (x : ALane) (_ : LaneCtx P p t x)
    (j pc : Nat), pcOK P p j pc → M.Good nb (M.nit P) t (ep P p j pc) (st P p x j pc).dsts
  site : ∀ (P : Inputs) (_ : M.PR exps P) (_ : M.LV exps P) (p : Nat) (_ : p < M.gm P * M.gn P)
    (tf : Fin 32 → Fin 128) (xf : Fin 32 → ALane) (_ : ∀ l, LaneCtx P p (tf l) (xf l))
    (j pc : Nat) (i : Instr) (aw : AW) (lane : Fin 32),
    (∀ l, aw l = st P p (xf l) j pc) → pcOK P p j pc → K[pc]? = some i →
    i.lanes aw.regs (fun _ => true) lane = true →
    SiteOK exps P nb (M.nit P) p (tf lane) (ep P p j pc) i aw lane

/-- thread number in the block (2 warps) -/
def tix (w : Fin 4) (l : Fin 32) : Fin 128 := ⟨32 * w.val + l.val, by omega⟩

theorem tix_ne {w w' : Fin 4} {l l' : Fin 32} (h : w ≠ w' ∨ l ≠ l') : tix w l ≠ tix w' l' := by
  intro e
  have e' : 32 * w.val + l.val = 32 * w'.val + l'.val := congrArg Fin.val e
  have e2 : w.val = w'.val ∧ l.val = l'.val := by omega
  rcases h with h | h
  · exact h (Fin.ext e2.1)
  · exact h (Fin.ext e2.2)

theorem blk_ne {gx gy gz : Nat} (hy : gy = 1) (hz : gz = 1) {k k' : BlockId gx gy gz}
    (h : k ≠ k') : k.1.val ≠ k'.1.val := by
  intro e; apply h
  obtain ⟨a, b, c⟩ := k
  obtain ⟨a', b', c'⟩ := k'
  have e1 : a = a' := Fin.ext e
  have e2 : b = b' := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
  have e3 : c = c' := Fin.ext (by have := c.isLt; have := c'.isLt; omega)
  rw [e1, e2, e3]

def x0 {gx gy gz : Nat} (start : Grid gx gy gz 4) (k : BlockId gx gy gz) (w : Fin 4)
    (l : Fin 32) : ALane := ⟨start.warp k w l, [], []⟩

/-- what `validLaunch (moe2Rule exps)` gives -/
def inp {gx gy gz : Nat} (start : Grid gx gy gz 4) : Inputs := ⟨start.params,start.global⟩
structure VL (exps : Nat) {gx gy gz : Nat} (start : Grid gx gy gz 4) : Prop where
  vs : start.validStart
  as : ∀ k w lane, start.async k w lane = { pending := [], groups := [], completed := 0 }
  gx : gx = M.gm (inp start) * M.gn (inp start)
  gy : gy = 1
  gz : gz = 1
  pr : M.PR exps (inp start)
  lv : M.LV exps (inp start)

theorem ctx {gx gy gz : Nat} (start : Grid gx gy gz 4) (v : VL exps start) (k : BlockId gx gy gz)
    (w : Fin 4) (l : Fin 32) : LaneCtx (inp start) k.1.val (tix w l) (x0 start k w l) :=
  ⟨(v.vs k w l).1, (v.vs k w l).2.1, rfl, rfl⟩

theorem hpk {gx gy gz : Nat} (start : Grid gx gy gz 4) (v : VL exps start) (k : BlockId gx gy gz) :
    k.1.val < M.gm (inp start) * M.gn (inp start) := Nat.lt_of_lt_of_eq k.1.isLt v.gx

def Wire.AI {K : List Instr} {nb : Nat} (W : Wire exps K nb) {gx gy gz : Nat} (start : Grid gx gy gz 4)
    (k : BlockId gx gy gz) (w : Fin 4) (E pc : Nat) (aw : AW) : Prop :=
  ∃ j, W.pcOK (inp start) k.1.val j pc ∧ E = W.ep (inp start) k.1.val j pc ∧
    ∀ l, aw l = W.st (inp start) k.1.val (x0 start k w l) j pc

theorem Wire.siteAt {K : List Instr} {nb : Nat} (W : Wire exps K nb) {gx gy gz : Nat}
    (start : Grid gx gy gz 4) (v : VL exps start) (k : BlockId gx gy gz) (w : Fin 4) (j pc : Nat)
    (i : Instr) (aw : AW) (lane : Fin 32)
    (haw : ∀ l, aw l = W.st (inp start) k.1.val (x0 start k w l) j pc)
    (hok : W.pcOK (inp start) k.1.val j pc) (hk : K[pc]? = some i)
    (hl : i.lanes aw.regs (fun _ => true) lane = true) :
    SiteOK exps (inp start) nb (M.nit (inp start)) k.1.val (tix w lane) (W.ep (inp start) k.1.val j pc) i aw lane :=
  W.site (inp start) v.pr v.lv k.1.val (hpk start v k) (fun l => tix w l)
    (fun l => x0 start k w l) (fun l => ctx start v k w l) j pc i aw lane haw hok hk hl

def Wire.cert {K : List Instr} {nb : Nat} (W : Wire exps K nb) {gx gy gz : Nat}
    (start : Grid gx gy gz 4) (v : VL exps start) : Cert K start (LP exps (inp start)) where
  D := W.D
  okK := W.okK
  aw0 := fun k w l => x0 start k w l
  sim0 := fun k w =>
    ⟨fun l => LSim.rfl' _ _,
     fun l => by
       show ((start.async k w l).pending.map fun c => c.dst) = []
       rw [v.as k w l]; rfl,
     fun l => by
       show ((start.async k w l).groups.map fun g => g.map fun c => c.dst) = []
       rw [v.as k w l]; rfl⟩
  AI := W.AI start
  init := fun k w =>
    ⟨0, W.ok_init _ _, (W.ep_init _ _).symm, fun l => (W.st_init _ _ _).symm⟩
  next := by
    intro k w E pc aw i ⟨j, hok, hE, haw⟩ hk hc
    obtain ⟨h1, h2, h3⟩ := W.next (inp start) v.pr k.1.val (hpk start v k) (tix w 0)
      (x0 start k w 0) (ctx start v k w 0) j pc i aw.regs 0
      (by show (aw 0).regs = _; rw [haw 0]) hok hk hc
    exact ⟨j, h1, by rw [hE, h2], fun l => by
      show lstep (inp start) i (aw l) = _
      rw [haw l, h3]⟩
  jump := by
    intro k w E pc aw i tl pc' ⟨j, hok, hE, haw⟩ hk hc hf
    obtain ⟨j', h1, h2, h3⟩ := W.jump (inp start) v.pr k.1.val (hpk start v k) (tix w 0)
      (x0 start k w 0) (ctx start v k w 0) j pc i aw.regs 0 tl pc'
      (by show (aw 0).regs = _; rw [haw 0]) hok hk hc hf
    exact ⟨j', h1, by rw [hE, h2], fun l => by rw [haw l, h3]⟩
  pass := by
    intro k w E pc aw i ⟨j, hok, hE, haw⟩ hk hc
    obtain ⟨h1, h2, h3⟩ := W.pass (inp start) k.1.val j pc i hok hk (control_sync i aw.regs hc)
    exact ⟨j, h1, by rw [hE, h2], fun l => by rw [haw l, h3]⟩
  fin := by
    intro k w w' E pc pc' aw aw' i i' ⟨j, hok, hE, _⟩ ⟨j', hok', hE', _⟩ hk hk' hc hc'
    exact W.fin _ v.pr k.1.val j pc j' pc' i i' hok hok' (hE.symm.trans hE') hk hk'
      (control_stop i aw.regs hc) (control_sync i' aw'.regs hc')
  distinct := W.distinct
  syncPC := by
    intro k w v' E pc q aw av i i' ⟨j, h, e, _⟩ ⟨j', h', e', _⟩ hk hk' ⟨b, hb⟩ hc
    exact W.barUnique _ v.pr k.1.val j pc j' q i i' h h' (e.symm.trans e') hk hk'
      (by simp [isBar, hb]) (control_sync _ _ hc)
  noDone := by
    intro k w v' E pc q aw av i i' ⟨j, h, e, _⟩ ⟨j', h', e', _⟩ hk hk' ⟨b, hb⟩ hc
    exact W.fin _ v.pr k.1.val j' q j pc i' i h' h (e'.symm.trans e) hk' hk
      (control_stop _ _ hc) (by simp [isBar, hb])
  returnOK := by
    intro k w E pc aw i ⟨j, h, e, haw⟩ hk hr
    have ret : isRet i = true := by simp [isRet, hr]
    constructor
    · intro l
      rw [haw l]
      exact W.retNil _ v.pr k.1.val j pc i h hk ret (tix w l) _ (ctx start v k w l)
    · intro v' q av i' ⟨j', h', e', _⟩ hk' hc
      exact W.fin _ v.pr k.1.val j pc j' q i i' h h' (e.symm.trans e') hk hk' ret
        (control_sync _ _ hc)
  AllowS := fun _ E w l a => M.AllowS nb (M.nit (inp start)) (tix w l) E a
  GOK := fun k w l a => M.GOKp exps (inp start) k.1.val (tix w l) a
  load_nc := fun _ _ _ _ _ _ _ _ g g' => M.load_nc _ v.pr v.lv g g'
  CopyOK := fun _ E w l d => M.CopyOK nb (M.nit (inp start)) (tix w l) E d
  ev := by
    intro k w E pc aw i lane a ⟨j, hok, hE, haw⟩ hk hl ha
    obtain ⟨g1, g2, _, _⟩ := (W.siteAt start v k w j pc i aw lane haw hok hk hl).acc a ha
    subst hE
    exact ⟨g1, g2⟩
  allow_nc := fun _ _ _ _ _ _ _ _ h h' hne hov hw =>
    M.allow_nc nb (M.nit (inp start)) (tix_ne hne) h h' hov hw
  gok_nc := by
    intro k w l a k' w' l' a' g g' hne hov hw
    refine M.gok_nc (inp start) v.pr v.lv k.1.val k'.1.val (hpk start v k) (hpk start v k')
      (tix w l) (tix w' l') ?_ a a' g g' hov hw
    rcases hne with h | h
    · exact Or.inl (blk_ne v.gy v.gz h)
    · exact Or.inr (tix_ne h)
  gok_self := fun k w l a a' g g' hov hw =>
    M.gok_self (inp start) v.pr v.lv k.1.val (tix w l) a a' g g' hov hw
  copies := by
    intro k w E pc aw lane d ⟨j, hok, hE, haw⟩ hd
    subst hE
    rw [haw lane] at hd
    exact (W.copies (inp start) v.pr k.1.val (tix w lane) _ (ctx start v k w lane) j pc hok).2 d hd
  copy_nc := fun _ _ _ _ _ _ _ _ h h' hne hov =>
    M.copy_nc nb (M.nit (inp start)) (tix_ne hne) h h' hov
  own3 := by
    intro k w E pc aw i lane a d ⟨j, hok, hE, haw⟩ hk _ hl ha hd1 hd2 hov
    exact ((W.siteAt start v k w j pc i aw lane haw hok hk hl).acc a ha).2.2.2 d hd1 hd2 hov
  safe := by
    intro k w E pc aw i lane ⟨j, hok, hE, haw⟩ hk hl
    have s := W.siteAt start v k w j pc i aw lane haw hok hk hl
    exact ⟨s.defd, fun a ha => (s.acc a ha).2.2.1⟩

theorem Wire.raceFree {K : List Instr} {nb : Nat} (W : Wire exps K nb) : raceFreeFor (moe2Rule exps) K := by
  intro ar gx gy gz n start hv
  obtain ⟨hvs, _, _, _, _, has, hn, hg, hp, hm, hl⟩ := hv
  subst hn
  have g : gm (inp start) * gn (inp start) < 2^31 := Nat.lt_of_le_of_lt (Nat.le_of_eq hg.1.symm) hg.2.2.2
  have pr := M.pr_of (e := exps) (inp start) g hp hm
  have v : VL exps (gx := gx) (gy := gy) (gz := gz) start :=
    ⟨hvs, has, hg.1, hg.2.1, hg.2.2.1, pr, hl⟩
  exact (W.cert start v).raceFree ar

theorem Wire.safe {K : List Instr} {nb : Nat} (W : Wire exps K nb) : safeFor (moe2Rule exps) K := by
  intro ar gx gy gz n start hv
  obtain ⟨hvs, _, _, _, _, has, hn, hg, hp, hm, hl⟩ := hv
  subst hn
  have g : gm (inp start) * gn (inp start) < 2^31 := Nat.lt_of_le_of_lt (Nat.le_of_eq hg.1.symm) hg.2.2.2
  have pr := M.pr_of (e := exps) (inp start) g hp hm
  have v : VL exps (gx := gx) (gy := gy) (gz := gz) start :=
    ⟨hvs, has, hg.1, hg.2.1, hg.2.2.1, pr, hl⟩
  exact (W.cert start v).safeGrid ar

end PL
--- AGENT
