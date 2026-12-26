import SolitonClassification.NearMinimum.WaveMass

/-! # The wave label determines the limiting scale and all four parameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

def massStar := Ray.mass Ray.center

theorem mass_pos : 0<massStar := Ray.mass_pos ⟨cpos,cend.le⟩

def star (n : ℕ) := √(Wave.target n/(2*massStar))

theorem star_nonneg (n : ℕ) : 0≤star n := Real.sqrt_nonneg _

def labels (P : ℕ → Profile) (u j : ℕ → ℝ) (n : ℕ) := number (P n) (u n) (j n)

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem pair : Pair P Y W y f r v w σ τ := ⟨c.left.toSide,c.right.toSide⟩

theorem total :
    Tendsto (fun n => Wave.target (labels P u j n)/(D*(P n).A)^2) atTop (𝓝 (2*massStar)) := by
  rw [two_mul]
  refine (c.left.peak.add c.right.peak).congr' ?_
  filter_upwards [c.label] with n h
  rw [←add_div,h.phase_sum (show (0:ℝ)∈Icc _ _ from ⟨h.left.le,h.right.le⟩)]
  rfl

theorem many : Tendsto (labels P u j) atTop atTop := by
  have l := c.total.pos_mul_atTop (mul_pos two_pos mass_pos)
    (frequency_high c.left.center.short)
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine (l.atTop_div_const (_root_.half_pos cycle_pos)).congr ?_
  intro n
  have k := mul_pos D_pos (P n).Ap
  rw [div_mul_cancel₀ _ (sq_pos_of_pos k).ne',Wave.target,mul_div_cancel_right₀ _
    (_root_.half_pos cycle_pos).ne']

theorem reference_limit :
    Tendsto (fun n => star (labels P u j n)/(D*(P n).A)) atTop (𝓝 1) := by
  have k := mul_pos two_pos mass_pos
  have l := (c.total.div_const (2*massStar)).sqrt
  rw [div_self k.ne',Real.sqrt_one] at l
  apply l.congr
  intro n
  have a : 0≤Wave.target (labels P u j n) :=
    mul_nonneg (Nat.cast_nonneg _) (_root_.half_pos cycle_pos).le
  rw [div_right_comm,Real.sqrt_div (div_nonneg a k.le),
    Real.sqrt_sq (mul_pos D_pos (P n).Ap).le]
  rfl

theorem higher :
    Tendsto (fun n => star (labels P u j n)) atTop atTop := by
  apply (c.reference_limit.pos_mul_atTop one_pos
    (c.left.center.short.high.const_mul_atTop D_pos)).congr
  intro n
  exact div_mul_cancel₀ _ (mul_pos D_pos (P n).Ap).ne'

end CutPair
end Radial

end

/-! ## Re-express the quantized rotation using the actual wave label -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

def delta (n : ℕ) := (star n)^(-((2:ℝ)/3))
def rotation (p : Profile) (n : ℕ) := p.b/delta n

theorem rotation_eq (p : Profile) (n : ℕ) :
    rotation p n=(pitch p/rootD/centreMass)*(star n/(D*p.A))^((2:ℝ)/3) := by
  have a := p.Ap
  have b := D_pos
  have m := centreMass_pos
  have k := rootD_pos
  have r := unit_pos p
  have h : (D*p.A)^((2:ℝ)/3)=(Excess.unit p^2)⁻¹ := by
    rw [Excess.unit,inv_pow,inv_inv,← Real.rpow_mul_natCast (mul_pos b a).le]
    norm_num
  rw [rotation,delta,Real.rpow_neg (star_nonneg _),div_inv_eq_mul,
    Real.div_rpow (star_nonneg _) (mul_pos b a).le,h,div_inv_eq_mul,pitch_eq]
  change _=rootD*(p.b/Excess.unit p^2*centreMass)/rootD/centreMass*_
  field_simp

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem pitch_limit :
    Tendsto (fun n => rotation (P n) (labels P u j n)) atTop
      (𝓝 (-((σ+τ)/2)*Cf/centreMass)) := by
  have l := c.reference_limit.rpow_const (p:=(2:ℝ)/3) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at l
  have h := ((c.pair.choice.speed.div_const rootD).div_const centreMass).mul l
  rw [mul_one,cStar,show -((σ+τ)/2)*(rootD*Cf)/rootD= -((σ+τ)/2)*Cf by
    have := rootD_pos; field_simp] at h
  exact h.congr fun n => (rotation_eq _ _).symm

theorem small_scale : Tendsto (fun n => delta (labels P u j n)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp c.higher

end CutPair
end Radial

end

/-! ## The four independent parameters approach their predicted limits -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

def unknowns (p : Profile) (x u j : ℝ) : Vector4 :=
  ![run p x 1 u/star (number p u j),
    run p x (-1) j/star (number p u j),p.c.k x,rotation p (number p u j)]

def expected (σ τ : ℝ) : Vector4 :=
  ![1,1,0,-((σ+τ)/2)*Cf/centreMass]

theorem normalized {a b : ℕ → ℝ} (h : ∀ n, 0<r n)
    (u : Tendsto (fun n => a n/r n) atTop (𝓝 1))
    (v : Tendsto (fun n => b n/r n) atTop (𝓝 1)) :
    Tendsto (fun n => a n/b n) atTop (𝓝 1) := by
  have k := u.div v one_ne_zero
  rw [div_one] at k
  exact k.congr fun n => div_div_div_cancel_right₀ (h n).ne' _ _

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem parameters :
    Tendsto (fun n => unknowns (P n) (y n) (u n) (j n)) atTop (𝓝 (expected σ τ)) := by
  apply tendsto_pi_nhds.mpr
  have a := c.reference_limit
  have k := fun n => mul_pos D_pos (P n).Ap
  intro i
  fin_cases i
  · exact normalized k c.left.factor a
  · exact normalized k c.right.factor a
  · exact tendsto_pi_nhds.mp c.left.center.jet_zero 0
  exact c.pitch_limit

end CutPair

theorem parameter_limits (g : Vanishing P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W y σ τ,
      MarkedReturn (P ∘ φ) Y W y ∧ TurnChoice (P ∘ φ) σ τ ∧
      ∀ q, 0<q → q<ρ → ∃ u j,
        Tendsto (labels (P ∘ φ) u j) atTop atTop ∧
        Tendsto (fun n => unknowns (P (φ n)) (y n) (u n) (j n)) atTop (𝓝 (expected σ τ)) ∧
        ∀ᶠ n in atTop, Wave.Label (P (φ n)).slow (parameter 1 (u n))
          (parameter (-1) (j n)) σ τ (labels (P ∘ φ) u j n) := by
  obtain ⟨φ,h,Y,W,y,f,r,v,w,σ,τ,k⟩ := both g
  refine ⟨φ,h,Y,W,y,σ,τ,k.left.center,k.choice,fun q a b => ?_⟩
  obtain ⟨u,j,c⟩ := k.sections a b
  exact ⟨u,j,c.many,c.parameters,c.label⟩

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.total
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.many
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.reference_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.pitch_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.small_scale
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.parameters
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.parameter_limits
