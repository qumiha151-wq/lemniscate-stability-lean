import Migration.Carrier.Correction.PulseIdentities

/-! # Simultaneous derivative identities of the actual pulse and three heat profiles -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}

structure Setup where
  F : Pulse.Family
  S : Band
  N : ℝ
  κ : ℝ
  J : ℕ
  window : Window F N κ
  order : 0<J

namespace Setup
variable (A : Setup)

def l := amplitude A.N A.κ
def e := base A.N A.κ
def D := peak A.N
def d := A.S.d A.e A.D
def limiting := A.S.limit A.e A.D
def first := balanced (A.F.gain A.l) A.N
def other := Lift.initial A.N
def heat (j : ℕ) (t q : ℝ) :=
  field A.first A.J 0 j t q + field A.other A.J 0 j t q

theorem large : 1≤A.N := by linarith [A.window.large]
theorem gain : |A.l|≤A.F.ε := A.window.gain
theorem first_reg : Regular A.first := (regular A.F A.gain).balanced_reg A.N
theorem other_reg : Regular A.other := lift_regular A.window.large A.window.lift
theorem thickness_pos (t : ℝ) : 0<A.d t :=
  (base_pos A.window.pos _).trans_le (A.S.d_lower (peak_pos A.window.pos).le _ t)

def input (t q : ℝ) : Site where
  s := sin q
  c := cos q
  d := A.d t
  last := A.limiting
  ε := exp (t/2)
  y := A.F.y A.l A.N t q
  z := A.F.z A.l A.N t q
  zq := A.F.zq A.l A.N t q
  b := A.F.B A.l A.N t q
  D := A.F.D A.l A.N t q
  V := A.F.V A.l A.N t q
  I := A.F.I A.l A.N t q
  E := A.F.heightError A.l A.N t q
  P := A.F.massError A.l A.N t q
  w := A.heat 0 t q + A.S.U A.e A.D t q
  L := A.heat 1 t q + A.S.Z A.e A.D t q
  Lq := A.heat 2 t q + A.S.Zq A.e A.D t q
  Z := A.S.Z A.e A.D t q

theorem trig (t q : ℝ) : (A.input t q).s^2 + (A.input t q).c^2 = 1 := sin_sq_add_cos_sq q

theorem eps (t q : ℝ) : 0<(A.input t q).ε := exp_pos _

theorem mass_pos (t q : ℝ) : 0<(A.input t q).M := by
  change 0 < sin q^2 + A.d t^2 * cos q^2
  have := A.thickness_pos t
  by_cases s : sin q=0
  · rw [show cos q^2=1 by linarith [sin_sq_add_cos_sq q,congrArg (fun x : ℝ => x^2) s]]
    positivity
  positivity

theorem divisible (t q : ℝ) :
    (A.input t q).b = sin q * ((A.input t q).b / sin q) := Input.divisible _ _ _ _ _

theorem value (t q : ℝ) :
    (A.input t q).y + (A.input t q).w = past A.F A.S A.N A.κ A.J t q := by
  rw [past,Pi.add_apply,evenPart,core,add_assoc]
  rfl

end Setup

end

/-! ## Spatial and temporal laws of the actual three slow heat solutions -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
namespace Setup
variable (A : Setup)

theorem heat_q (j : ℕ) (t q : ℝ) :
    HasDerivAt (A.heat j t) (A.heat (j+1) t q) q :=
  (A.first_reg.spatial A.J 0 j t q).add (A.other_reg.spatial A.J 0 j t q)

theorem heat_t (u : t≤0) (q : ℝ) :
    HasDerivAt (fun v => A.heat 0 v q) (-A.heat 2 t q - A.heat 0 t q) t := by
  have k {g : ℝ → ℝ} (d : Regular g) :
      HasDerivAt (fun v => field g A.J 0 0 v q)
        (-field g A.J 0 2 t q - field g A.J 0 0 t q) t := by
    have h := d.temporal A.order 0 t q
    apply h.congr_deriv
    rw [←h.deriv,d.equation A.order u,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,
      iteratedDeriv_one,show deriv (field g A.J 0 0 t) = field g A.J 0 1 t from
      funext fun y => (d.spatial _ _ _ _ y).deriv,(d.spatial _ _ _ _ q).deriv]
  apply ((k A.first_reg).add (k A.other_reg)).congr_deriv
  unfold heat
  ring

theorem w_q (t q : ℝ) :
    HasDerivAt (fun y => (A.input t y).w) (A.input t q).L q :=
  (A.heat_q 0 t q).add (A.S.U_q A.e A.D t q)

theorem L_q (t q : ℝ) :
    HasDerivAt (fun y => (A.input t y).L) (A.input t q).Lq q :=
  (A.heat_q 1 t q).add (A.S.Z_q A.e A.D t q)

theorem w_t (u : t≤0) (q : ℝ) :
    HasDerivAt (fun v => (A.input v q).w) (-(A.input t q).Lq-(A.input t q).w) t := by
  apply ((A.heat_t u q).add (A.S.U_t A.e A.D t q)).congr_deriv
  simp only [input]
  ring

theorem y_q (t q : ℝ) :
    HasDerivAt (fun y => (A.input t y).y) (A.input t q).z q :=
  ((A.F.y_smooth A.gain A.large t).differentiable (by simp) q).hasDerivAt

theorem z_q (t q : ℝ) :
    HasDerivAt (fun y => (A.input t y).z) (A.input t q).zq q :=
  ((A.F.z_smooth A.gain A.large t).differentiable (by simp) q).hasDerivAt

end Setup

end

/-! ## Pulse fields, flux primitive and signed turning values in the common variables -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
namespace Setup
variable (A : Setup)

def yRate (t q : ℝ) :=
  let x := A.input t q
  x.E + 2*(x.b/x.s)*x.c*x.z - 2*x.b*x.zq - x.zq - x.y

theorem y_t (u : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun v => (A.input v q).y) (A.yRate t q) (Iic 0) t := by
  apply (Input.time_height A.window u q).congr_deriv
  unfold yRate
  simp only [input,Pulse.Family.heightError,Pulse.Family.zq,l]
  ring

theorem current (u : t≤0) (q : ℝ) :
    let x := A.input t q
    HasDerivAt (fun y => sin y^2 * (A.input t y).b) (x.s^2/x.premass*x.I) q :=
  Input.middle A.gain A.large u q

theorem I_q (u : t≤0) (q : ℝ) :
    HasDerivAt (fun y => (A.input t y).I) (deriv (fun y => (A.input t y).I) q) q :=
  ((A.F.I_smooth A.gain A.large u).differentiable (by simp) q).hasDerivAt

theorem mass_t (u : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun v => (A.input v q).premass + (A.input v q).P)
      (deriv (fun y => (A.input t y).I) q) (Iic 0) t :=
  Input.integrated_flux A.gain A.large u q

theorem metric (u : t≤0) (q : ℝ) :
    0<(A.input t q).D ∧ (A.input t q).D^2=1+2*(A.input t q).b :=
  (Input.root A.gain A.large u q).2

theorem turn_L (s : sin q=0) (t : ℝ) : (A.input t q).z + (A.input t q).L = A.d t * cos q := by
  have d := (A.y_q t q).add (A.w_q t q)
  rw [show ((fun x => (A.input t x).y) + fun x => (A.input t x).w) =
    past A.F A.S A.N A.κ A.J t from funext (A.value t)] at d
  rw [←d.deriv,A.window.turn s]
  rfl

end Setup

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Setup.mass_pos
#print axioms MigrationGeometry.Carrier.Correction.Setup.value
#print axioms MigrationGeometry.Carrier.Correction.Setup.w_t
#print axioms MigrationGeometry.Carrier.Correction.Setup.L_q
#print axioms MigrationGeometry.Carrier.Correction.Setup.y_t
#print axioms MigrationGeometry.Carrier.Correction.Setup.mass_t
#print axioms MigrationGeometry.Carrier.Correction.Setup.turn_L
