import Agent.FlashAttention.Helper.Link

--- AGENT
namespace FA
open Instr
set_option autoImplicit false
-- Factor the trace induction from the particular one-way instruction map.
structure Witness (K : List Instr) where
  Inv : Ctx → Nat → Nat → State → Prop
  Sync : Ctx → Nat → Nat → Prop
  basicK : K.all basic = true
  init : ∀ {c s}, Env c s → (∀ l, s.async l = ⟨[],[],0⟩) → Inv c 0 0 s
  mem : ∀ {c e pc s t}, Inv c e pc s → s.params = t.params → s.warp = t.warp →
    s.async = t.async → Inv c e pc t
  site : ∀ {c e pc s gx gy i}, Inv c e pc s → Bound c gx gy → K[pc]? = some i →
    ∃ red, Local c (flashRule.launch gx gy 108 c.p) e s i.core red ∧
      (red = true → K[pc+1]? = some (.bar_sync 0))
  openInv : ∀ {c e pc s}, Inv c e pc s → ∀ l {x}, x ∈ (aq (s.async l)).all → Open c e l x
  lt : ∀ {c e pc}, Sync c e pc → e < lastE c
  eq : ∀ {c d e pc q}, Sync c e pc → Sync d e q → c.p = d.p → c.z = d.z → c.ar = d.ar → pc = q
  run : ∀ {c e pc s q t}, Inv c e pc s → warpStep c.ar K pc s = some (⟨q,.running⟩,t) → Inv c e q t
  pass : ∀ {c e pc s}, Inv c e pc s → K[pc]? = some (.bar_sync 0) →
    Sync c e pc ∧ Inv c (e+1) (pc+1) s
  finish : ∀ {c e pc s}, Inv c e pc s → K[pc]? = some .ret → e = lastE c ∧ ∀ l, (s.async l).open = []

def Link.witness {K : List Instr} (C : Link K) : Witness K where
  Inv := C.Inv
  Sync := C.Sync
  basicK := C.basicK
  init := C.init
  mem := C.mem
  site := C.site
  openInv := C.openInv
  lt := Link.Sync.lt
  eq := Link.Sync.eq
  run := fun h hw => C.result h hw
  pass := C.pass
  finish := C.finish
end FA
--- AGENT
