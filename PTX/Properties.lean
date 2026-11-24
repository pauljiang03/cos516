import DSL.Execution

-- each register not in d remains unchanged
-- left: value of register r in lane l after mma executes from state s
-- right: value of register r in lane l in state s before mma
theorem stepMma_other (mma : MmaFunc) (ops : MmaOperands) (s : WarpState) (l : Fin 32)
    (r : Reg32) (hr : r ∉ ops.d.toList) :
    (stepMma mma ops s l).r32 r = (s l).r32 r := by
  simp only [stepMma]
  split
  · rename_i j hj
    have hl := Vector.finIdxOf?_toList (a := r) (xs := ops.d)
    rw [hj, Option.map_some, List.finIdxOf?_eq_some_iff] at hl
    exact absurd (by rw [← hl.1]; simp) hr
  · rfl

-- d[i] holds output i of mma for that lane
-- left: value of register d[i] in lane l after mma executes from state s
-- right: output i that mma outputs for lane l when inputs are 32 sets of a, b, and c from warp in state s
theorem stepMma_d (mma : MmaFunc) (ops : MmaOperands) (s : WarpState) (l : Fin 32) (i : Fin 4) :
    (stepMma mma ops s l).r32 ops.d[i] = (mma (ops.readInputs s) l)[i] := by
  simp only [stepMma]
  split
  · rename_i j hj
    have hl := Vector.finIdxOf?_toList (a := ops.d[i]) (xs := ops.d)
    rw [hj, Option.map_some, List.finIdxOf?_eq_some_iff] at hl
    have : j = i :=
      Fin.ext (ops.dDistinct.eq_of_getElem_eq (by simp) (by simp) (by simpa using hl.1))
    subst this; rfl
  · rename_i hn
    have hl := Vector.finIdxOf?_toList (a := ops.d[i]) (xs := ops.d)
    rw [hn, Option.map_none, List.finIdxOf?_eq_none_iff] at hl
    exact absurd (by simp) hl

-- same as stepMma_other, but for vector of registers read with readRegs
-- as opposed to one register read with .r32
-- assume no register of regs is in d
-- left: values of regs in lane l after mma executes from state s
-- right: values of regs in lane l in state s before mma
theorem readRegs_stepMma {n : Nat} (mma : MmaFunc) (ops : MmaOperands) (s : WarpState) (l : Fin 32)
    (regs : Vector Reg32 n) (h : ∀ r ∈ regs.toList, r ∉ ops.d.toList) :
    readRegs (stepMma mma ops s) l regs = readRegs s l regs := by
  apply Vector.ext; intro k hk
  simp only [readRegs, Vector.getElem_map]
  exact stepMma_other mma ops s l _ (h _ (by simp))

-- first mma does not change the inputs of the second mma, if the first mma does not write to them
-- assume mma o1 writes to no input register of mma o2
-- left: inputs (a, b, c) that o2 reads in lane l after mma o1 executes from state s
-- right: inputs (a, b, c) that o2 reads in lane l in state s, before mma o1
theorem readInputs_stepMma (mma : MmaFunc) (o1 o2 : MmaOperands) (s : WarpState) (l : Fin 32)
    (ha : ∀ r ∈ o2.a.toList, r ∉ o1.d.toList)
    (hb : ∀ r ∈ o2.b.toList, r ∉ o1.d.toList)
    (hc : ∀ r ∈ o2.c.toList, r ∉ o1.d.toList) :
    o2.readInputs (stepMma mma o1 s) l = o2.readInputs s l := by
  simp only [MmaOperands.readInputs]
  rw [readRegs_stepMma _ _ _ _ _ ha, readRegs_stepMma _ _ _ _ _ hb, readRegs_stepMma _ _ _ _ _ hc]

-- two mmas that read the same input values write the same output values (regs and states can be different)
-- assume o1 from s and o2 from t
-- left: value of register d[i] of o1 in lane l, after mma o1 executes from state s
-- right: value of register d[i] of o2 in lane l, after mma o2 executes from state t
theorem stepMma_congr (mma : MmaFunc) (o1 o2 : MmaOperands) (s t : WarpState)
    (l : Fin 32) (i : Fin 4) (h : o1.readInputs s = o2.readInputs t) :
    (stepMma mma o1 s l).r32 o1.d[i] = (stepMma mma o2 t l).r32 o2.d[i] := by
  rw [stepMma_d, stepMma_d, h]

-- DSL's "float" add is commutative (i.e. x + y = y + x)
-- left: x + y
-- right: y + x
theorem addF32_comm (ar : Arith) (x y : BitVec 32) : ar.addF32 x y = ar.addF32 y x := by
  unfold Arith.addF32
  by_cases h1 : x.toNat ≤ y.toNat <;> by_cases h2 : y.toNat ≤ x.toNat
  · have : x = y := BitVec.eq_of_toNat_eq (by omega)
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

-- if register r is a d register of ops, then r is d[i] for some index i
-- assume register r is in the list of d registers of ops
-- there is an index i from 0 to 3 for which ops.d[i] = r
theorem mem_d (ops : MmaOperands) (r : Reg32) (h : r ∈ ops.d.toList) :
    ∃ i : Fin 4, ops.d[i] = r := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  exact ⟨⟨k, by simpa using hk⟩, by simpa using e⟩

-- two mmas give the same state in each order if neither mma writes to a register that the other uses
-- assume o1 and o2 have no d register in common
-- assume o2 writes to no input register of o1 and vice versa
-- left: state of the warp after mma o1 then mma o2 from state s
-- right: state of the warp after mma o2 then mma o1 from state s
theorem stepMma_comm (mma : MmaFunc) (o1 o2 : MmaOperands) (s : WarpState)
    (hd : ∀ r ∈ o1.d.toList, r ∉ o2.d.toList)
    (ha1 : ∀ r ∈ o1.a.toList, r ∉ o2.d.toList)
    (hb1 : ∀ r ∈ o1.b.toList, r ∉ o2.d.toList)
    (hc1 : ∀ r ∈ o1.c.toList, r ∉ o2.d.toList)
    (ha2 : ∀ r ∈ o2.a.toList, r ∉ o1.d.toList)
    (hb2 : ∀ r ∈ o2.b.toList, r ∉ o1.d.toList)
    (hc2 : ∀ r ∈ o2.c.toList, r ∉ o1.d.toList) :
    stepMma mma o2 (stepMma mma o1 s) = stepMma mma o1 (stepMma mma o2 s) := by
  have e1 : o1.readInputs (stepMma mma o2 s) = o1.readInputs s :=
    funext fun l => readInputs_stepMma mma o2 o1 s l ha1 hb1 hc1
  have e2 : o2.readInputs (stepMma mma o1 s) = o2.readInputs s :=
    funext fun l => readInputs_stepMma mma o1 o2 s l ha2 hb2 hc2
  funext l
  apply LaneState.ext
  · rfl
  · funext r
    by_cases h1 : r ∈ o1.d.toList
    · obtain ⟨i, rfl⟩ := mem_d o1 r h1
      rw [stepMma_other mma o2 _ l _ (hd _ h1), stepMma_d, stepMma_d, e1]
    · by_cases h2 : r ∈ o2.d.toList
      · obtain ⟨i, rfl⟩ := mem_d o2 r h2
        rw [stepMma_d, e2, stepMma_other mma o1 _ l _ h1, stepMma_d]
      · rw [stepMma_other mma o2 _ l _ h2, stepMma_other mma o1 _ l _ h1,
            stepMma_other mma o1 _ l _ h1, stepMma_other mma o2 _ l _ h2]
  · rfl
  · rfl
