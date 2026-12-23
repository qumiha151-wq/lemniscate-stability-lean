import Migration.Carrier.WaveFlow.GraphFloor

/-! # Analytic inversion of the forward and reversed equations by flux substitution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

abbrev Data := Waves × Waves
variable {F G : Waves} {H : Data}

abbrev path := Law.heat.profile (by decide)
abbrev slope := Law.heat.shape (by decide) 1 (by decide)
abbrev second := Law.heat.shape (by decide) 2 le_rfl
def density : Waves →L[ℝ] Waves := -Law.reverse.lift 1 (by decide)
def gradient : Waves →L[ℝ] Waves := -Law.reverse.lift 2 le_rfl

theorem density_space (G : Waves) (j : ℕ) (t x : ℝ) :
    jet j t x (density G) = -jet (j+1) t x (Law.reverse.run G) := by
  rw [density,neg_apply,map_neg,jet_eq,jet_eq,Law.lift_read]

theorem gradient_value (G : Waves) (t x : ℝ) :
    view t x (gradient G) = jet 1 t x (density G) := by
  rw [gradient,neg_apply,map_neg,Law.lift_view,density_space]

theorem density_time (G : Waves) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => jet j s x (density G))
      (-jet (j+2) t x (density G) - jet (j+1) t x G) t := by
  simp only [density_space]
  apply (Law.reverse.equation (j+1) G x ht).neg.congr_deriv
  rw [show Law.reverse.sign = 1 by rfl,one_mul]
  change -(jet (j+1) t x G - jet (j+2+1) t x (Law.reverse.run G)) = _
  ring

def numer (z : ℝ) (p v : Waves) :=
  let w := times p p
  (2:ℝ) • v + z • times v v - (2:ℝ) • w - z • times w w

def vertical (z : ℝ) (F G : Waves) :=
  let p := slope z F
  let D := plusOne (z • times p p)
  times (numer z p (density G)) (second z F) + (F - D (D F))

def current (z : ℝ) (F G : Waves) :=
  let p := slope z F
  let D := plusOne (z • times p p)
  let V := plusOne (z • density G)
  z • times (numer z p (density G)) (D (gradient G)) -
    (2:ℝ) • V (V (V (times p (second z F)))) + (G - D (D (D G)))

def balance (z : ℝ) (H : Data) :=
  let J := current z H.1 H.2
  (vertical z H.1 J,J)

def balanced (z : ℝ) (H : Data) : Prop :=
  H.1 = vertical z H.1 H.2 ∧ H.2 = current z H.1 H.2

theorem balance_iff : H = balance z H ↔ balanced z H := by
  change H = (vertical z H.1 (current z H.1 H.2),current z H.1 H.2) ↔ _
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h.trans (congrArg (vertical z H.1) k.symm),k⟩
  rintro ⟨h,k⟩
  exact ⟨h.trans (congrArg (vertical z H.1) k),k⟩

theorem current_zero (F G : Waves) : current 0 F G =
    -(2:ℝ) • times (slope 0 0) (second 0 0) := by
  simp only [current,slope,second,Law.shape,zero_smul,add_zero,plusOne_zero,
    sub_self,zero_sub,neg_smul]

theorem balance_zero (H : Data) : balance 0 H = balance 0 0 := by
  simp only [balance,current_zero,vertical,slope,second,Law.shape,zero_smul,add_zero,
    plusOne_zero,sub_self]

end Auxiliary

end

/-! ## A triangular change of equations produces an analytic branch -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : E → ℝ} {p v f g : E → Waves}

theorem numer_diff (R : ContDiff ℝ ω r) (P : ContDiff ℝ ω p) (V : ContDiff ℝ ω v) :
    ContDiff ℝ ω (fun y => numer (r y) (p y) (v y)) := by
  have w := times_diff P P
  have two := contDiff_const (𝕜:=ℝ) (E:=E) (n:=ω) (c:=(2:ℝ))
  exact (((two.smul V).add (R.smul (times_diff V V))).sub
    (two.smul w)).sub (R.smul (times_diff w w))

theorem vertical_diff (R : ContDiff ℝ ω r) (U : ContDiff ℝ ω f) (W : ContDiff ℝ ω g) :
    ContDiff ℝ ω (fun y => vertical (r y) (f y) (g y)) := by
  have P := Law.heat.shape_smooth (by decide) (by decide : 1≤2) R U
  have Q := Law.heat.shape_smooth (by decide) (le_rfl : 2≤2) R U
  have B := R.smul (times_diff P P)
  have N := numer_diff R P (density.contDiff.comp W)
  exact (times_diff N Q).add (U.sub (plusOne_diff B (plusOne_diff B U)))

theorem current_diff (R : ContDiff ℝ ω r) (U : ContDiff ℝ ω f) (W : ContDiff ℝ ω g) :
    ContDiff ℝ ω (fun y => current (r y) (f y) (g y)) := by
  have P := Law.heat.shape_smooth (by decide) (by decide : 1≤2) R U
  have Q := Law.heat.shape_smooth (by decide) (le_rfl : 2≤2) R U
  have B := R.smul (times_diff P P)
  have V : ContDiff ℝ ω (fun y => density (g y)) := density.contDiff.comp W
  have I := R.smul V
  have N := numer_diff R P V
  have A := R.smul (times_diff N (plusOne_diff B (gradient.contDiff.comp W)))
  have T := plusOne_diff I (plusOne_diff I (plusOne_diff I (times_diff P Q)))
  exact (A.sub ((contDiff_const (c:=(2:ℝ))).smul T)).add
    (W.sub (plusOne_diff B (plusOne_diff B (plusOne_diff B W))))

end

theorem balance_diff : ContDiff ℝ ω (fun p : ℝ × Data => balance p.1 p.2) := by
  have R : ContDiff ℝ ω (fun p : ℝ × Data => p.1) := contDiff_fst
  have U : ContDiff ℝ ω (fun p : ℝ × Data => p.2.1) := contDiff_snd.fst
  have W : ContDiff ℝ ω (fun p : ℝ × Data => p.2.2) := contDiff_snd.snd
  have J := current_diff R U W
  exact (vertical_diff R U J).prodMk J

theorem branch : ∃ H : ℝ → Data, H 0 = balance 0 0 ∧ ContDiffAt ℝ ω H 0 ∧
    ∀ᶠ z in 𝓝 (0:ℝ), balanced z (H z) := by
  obtain ⟨H,h,r,e⟩ := coefficient_branch balance balance_diff _ balance_zero
  exact ⟨H,h,r,e.mono fun _ f => balance_iff.mp f⟩

end Auxiliary

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balance_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balance_iff
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.density_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.branch
