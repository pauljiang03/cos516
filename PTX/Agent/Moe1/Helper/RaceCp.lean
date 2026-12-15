import Agent.Moe1.Helper.RaceMask
import Agent.Moe1.Helper.RaceAddress

namespace M
open RaceLib
variable {e : Nat}

theorem cp_q19 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q19 (tv t) (BitVec.ofNat 32 p) P) (V.r57 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q19 P h l p hp t ha _ (mask_q19 P h l p hp t ha)

theorem cp_q20 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q20 (tv t) (BitVec.ofNat 32 p) P) (V.r59 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q20 P h l p hp t ha _ (mask_q20 P h l p hp t ha)

theorem cp_q21 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q21 (tv t) (BitVec.ofNat 32 p) P) (V.r62 (tv t) P) :=
  src_q21 P h l p hp t ha _ (mask_q21 P h l p hp t ha)

theorem cp_q22 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q22 (tv t) (BitVec.ofNat 32 p) P) (V.r62 (tv t) P) :=
  src_q22 P h l p hp t ha _ (mask_q22 P h l p hp t ha)

theorem cp_q23 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q23 (tv t) (BitVec.ofNat 32 p) P) (V.r64 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q23 P h l p hp t ha _ (mask_q23 P h l p hp t ha)

theorem cp_q24 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q24 (tv t) (BitVec.ofNat 32 p) P) (V.r66 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q24 P h l p hp t ha _ (mask_q24 P h l p hp t ha)

theorem cp_q25 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q25 (tv t) (BitVec.ofNat 32 p) P) (V.r69 (tv t) P) :=
  src_q25 P h l p hp t ha _ (mask_q25 P h l p hp t ha)

theorem cp_q26 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q26 (tv t) (BitVec.ofNat 32 p) P) (V.r69 (tv t) P) :=
  src_q26 P h l p hp t ha _ (mask_q26 P h l p hp t ha)

theorem cp_c53 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c53 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr145 (tv t) (BitVec.ofNat 32 p) P (c243 P j) (c280 j)) :=
  src_c53 P h l p hp t ha j _ (mask_c53 P h l p hp t ha j hj)

theorem cp_c54 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c54 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr147 (tv t) (BitVec.ofNat 32 p) P (c243 P j) (c280 j)) :=
  src_c54 P h l p hp t ha j _ (mask_c54 P h l p hp t ha j hj)

theorem cp_c55 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c55 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr150 (tv t) P (c243 P j) (c280 j)) :=
  src_c55 P h l p hp t ha j _ (mask_c55 P h l p hp t ha j hj)

theorem cp_c56 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c56 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr150 (tv t) P (c243 P j) (c280 j)) :=
  src_c56 P h l p hp t ha j _ (mask_c56 P h l p hp t ha j hj)
end M
