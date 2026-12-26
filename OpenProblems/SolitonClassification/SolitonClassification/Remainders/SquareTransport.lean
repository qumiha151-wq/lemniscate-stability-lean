import SolitonClassification.Remainders.MovingErrors

/-! # Control of squared lengths by the two scalar projections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}

theorem pair_comm (Z W : ℂ) : pairing Z W=pairing W Z := by
  simp only [pairing,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pair_sub (Z W V : ℂ) : pairing Z (W-V)=pairing Z W-pairing Z V := by
  rw [pairing,mul_sub,Complex.sub_re]
  rfl

theorem pair_sub_fst (Z W V : ℂ) : pairing (Z-W) V=pairing Z V-pairing W V := by
  rw [pairing,map_sub,sub_mul,Complex.sub_re]
  rfl

theorem pair_real (Z W : ℂ) (x : ℝ) : pairing Z ((x:ℂ)*W)=x*pairing Z W := by
  rw [pairing,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem pair_d (W : ℂ) (i : HasDerivAt F Z x) :
    HasDerivAt (fun t => pairing W (F t)) (pairing W Z) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (i.const_mul (conj W))

theorem Regulated.first_cap (h : Regulated d δ C) (x : ℝ) : ‖d.first x‖≤2*C := by
  refine ((norm_sub_le ..).trans (add_le_add (cos_bound x (d.U x)) (sin_bound x (d.V x)))).trans ?_
  rw [d.V_norm]
  linarith only [h.size x,d.r_le x,h.large]

theorem Regulated.second_cap (h : Regulated d δ C) (x : ℝ) : ‖d.second x‖≤2*C := by
  refine ((norm_add_le ..).trans (add_le_add (sin_bound x (d.U x)) (cos_bound x (d.V x)))).trans ?_
  rw [d.V_norm]
  linarith only [h.size x,d.r_le x,h.large]

theorem Regulated.load_axis (h : Regulated d δ C) (x : ℝ) :
    |pairing (d.first x) (d.force x-d.U x)|≤2*C*δ^2 := by
  rw [Face.first,fstAxis,pair_sub_fst,pair_comm (_ * _),pair_real,pair_comm (_ * _),pair_real,
    pair_comm _ (d.U x),pair_comm _ (d.V x)]
  exact (abs_sub ..).trans ((add_le_add (Pitch.product_bound (abs_cos_le_one _) (h.column x))
    (Pitch.product_bound (abs_sin_le_one _) (h.row x))).trans_eq (by ring))

end

/-! ## A second-order estimate on the projected first coordinate -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Fitted
variable (h : Fitted d δ C L X)
include h

theorem load_project (i : x∈Icc L X) (j : t∈Icc L X) :
    |pairing (d.first x) (d.force t-d.U t)|≤50002*C^2*δ^2 := by
  have h₀ := pair_abs (d.first x-d.first t) (d.force t-d.U t)
  rw [pair_sub_fst] at h₀
  have a := h.cp
  have b := h.pos
  have k := h₀.trans (mul_le_mul (h.coarse_frame j i).1 (h.error t)
    (norm_nonneg _) (by positivity))
  have c : C≤C^2 := by nlinarith only [h.large]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp (h.load_axis t),
    mul_le_mul_of_nonneg_right c (sq_nonneg δ)]

theorem pair_control (i : x∈Icc L X) (j : y∈Icc L X) :
    |pairing (d.first x) (d.first y)-pairing (d.first x) (d.first x)|≤
      200000*C^2*δ^2 := by
  obtain ⟨F,G,m⟩ := h.proxy
  let Z := d.first x
  have q := h.first_cap x
  let B := 8192*C*δ^3
  have a := h.cp
  have r := h.pos
  have p : 0≤B := by unfold B;positivity
  have k (t : ℝ) (v : t∈Icc L X) :
      ‖pairing Z (fstAxis F G t)-pairing Z (d.first t)‖≤(2*C*(2*B))/(t+δ)^1 := by
    rw [Real.norm_eq_abs,←pair_sub,pow_one,mul_div_assoc]
    exact (pair_abs ..).trans (mul_le_mul q (m.points h p v).1 (norm_nonneg _) (by positivity))
  have w (t : ℝ) (v : t∈Icc L X) :
      ∃ u, HasDerivAt (fun t => pairing Z (fstAxis F G t)) u t ∧
        ‖u‖≤50002*C^2*δ^2+(2*C*(2*B))/(t+δ)^(1+1) := by
    obtain ⟨u,dv,l⟩ := m.first_rate h v
    refine ⟨_,pair_d Z dv,?_⟩
    have z := (pair_abs ..).trans (mul_le_mul q l (norm_nonneg _) (by positivity))
    rw [pair_sub,pair_real] at z
    have b := Pitch.product_bound (abs_sin_le_one t) (h.load_project i v)
    rw [Real.norm_eq_abs,mul_div_assoc (2*C),abs_le]
    unfold Z B
    constructor <;> linarith only [abs_le.mp z,abs_le.mp b]
  have e := decay_control (f:=fun t => pairing Z (d.first t)) h.pos h.left le_rfl
    (by positivity) k w i j
  rw [Real.norm_eq_abs,pow_one] at e
  have f := h.left
  have b : (2*C*(2*B))/(L+δ)≤32768*C^2*δ^2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold B
    linarith only [show 0≤C^2*δ^2*L by positivity]
  apply e.trans
  linarith only [b,mul_le_mul_of_nonneg_left (h.length i j) (by positivity : 0≤50002*C^2*δ^2),
    show 0≤C^2*δ^2 by positivity]
end Fitted

end

/-! ## Transport of squared lengths in the first coordinate -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Fitted
variable (h : Fitted d δ C L X)
include h
/-- Squared lengths have a quadratic comparison even at a free endpoint. -/
theorem transport (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖d.first x‖^2≤‖d.first y‖^2+400000*C^2*δ^2 := by
  have u := h.pair_control i j
  have v := h.pair_control j i
  rw [pair_self,pair_comm] at u
  rw [pair_self] at v
  linarith only [abs_le.mp u,abs_le.mp v]
end Fitted

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Regulated.load_axis
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.load_project
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.pair_control
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.transport
