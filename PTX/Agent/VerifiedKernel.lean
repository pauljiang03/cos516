import Agent.Model.Main

structure VerifiedKernel (rule : LaunchRule) (kernel : List Instr) : Prop where
  wellFormed : rule.wellFormed kernel = true
  terminates : kernelTerminates kernel
  raceFree : raceFreeFor rule kernel
  safe : safeFor rule kernel

structure VerifiedRewrite {ι : Type} (rules : ι → LaunchRule) (a b : List Instr) : Prop where
  launch : ∃ i, launchExists (rules i)
  source : ∀ i, VerifiedKernel (rules i) a
  target : ∀ i, VerifiedKernel (rules i) b
  equivalent : kernelEquiv a b

variable {gx gy gz n : Nat} {rule : LaunchRule} {kernel : List Instr}
  {ι : Type} {rules : ι → LaunchRule} {a b : List Instr} {g : Grid gx gy gz n}

theorem VerifiedKernel.graphRaceFree (v : VerifiedKernel rule kernel) (h : g.validLaunch rule)
    (arith : Arith) : ∀ x, kernelExecution arith kernel g x → x.raceFree :=
  _root_.graphRaceFree arith kernel _ _ _ _ g (v.terminates arith _ _ _ _ g h.1)
    (v.raceFree arith _ _ _ _ g h)

theorem VerifiedKernel.outputs (v : VerifiedKernel rule kernel) (h : g.validLaunch rule)
    (arith : Arith) (out : GlobalMem) :
    kernelOutput arith kernel g out ↔ gridOutput arith kernel g out :=
  graphOutput arith kernel _ _ _ _ g (v.terminates arith _ _ _ _ g h.1)
    (v.raceFree arith _ _ _ _ g h) out

theorem VerifiedKernel.hasOutput (v : VerifiedKernel rule kernel) (h : g.validLaunch rule)
    (arith : Arith) : ∃ out, kernelOutput arith kernel g out := by
  obtain ⟨sched, c, hrun, hdone⟩ := v.terminates arith _ _ _ _ g h.1 []
  exact ⟨c.grid.global, (v.outputs h arith _).2 ⟨c.grid, ⟨sched, c, hrun, hdone, rfl⟩, rfl⟩⟩

theorem VerifiedRewrite.outputs (v : VerifiedRewrite rules a b) (i : ι)
    (h : g.validLaunch (rules i)) (arith : Arith) (out : GlobalMem) :
    kernelOutput arith a g out ↔ kernelOutput arith b g out :=
  ((v.source i).outputs h arith out).trans
    (((v.equivalent _ _ _ _ arith g).2 out).trans ((v.target i).outputs h arith out).symm)

theorem VerifiedRewrite.hasCommonOutput (v : VerifiedRewrite rules a b) :
    ∃ (i : ι) (gx gy gz n : Nat) (g : Grid gx gy gz n), g.validLaunch (rules i) ∧ 1 < gx * gy * gz ∧
      ∀ arith : Arith, ∃ out, kernelOutput arith a g out ∧ kernelOutput arith b g out := by
  obtain ⟨i, x, y, z, w, start, h, hm⟩ := v.launch
  refine ⟨i, x, y, z, w, start, h, hm, fun arith => ?_⟩
  obtain ⟨out, ha⟩ := (v.source i).hasOutput h arith
  exact ⟨out, ha, (v.outputs i h arith out).mp ha⟩
