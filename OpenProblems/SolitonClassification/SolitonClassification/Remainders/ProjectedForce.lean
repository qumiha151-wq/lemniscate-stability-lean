import SolitonClassification.Remainders.SupportCoordinates

/-! # Quadratic effects of the projected rotation on the support clock -/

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

def pairing (Z W : ℂ) := (conj Z*W).re

theorem pair_abs (Z W : ℂ) : |pairing Z W|≤‖Z‖*‖W‖ := by
  simpa only [pairing,norm_mul,RCLike.norm_conj] using Complex.abs_re_le_norm (conj Z*W)

theorem pair_self (Z : ℂ) : pairing Z Z=‖Z‖^2 := by
  rw [pairing,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem rotation_pair (p : Circuit) (Z W : ℂ) :
    pairing W (p.D*Z-Z)=(p.a-1)*pairing W Z+p.b*wedge Z W := by
  simp only [pairing,wedge,Circuit.D,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem dil (p : Circuit) (h : p.a^2+p.b^2=1) : |p.a-1|≤p.b^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr p.a_le)]
  nlinarith only [h,p.ap,p.a_le]

theorem deviation (p : Circuit) (h : p.a^2+p.b^2=1) (Z : ℂ) :
    ‖p.D*Z-Z‖≤2*|p.b| *‖Z‖ := by
  have k : |p.b|≤1 := by nlinarith only [h,sq_abs p.b,sq_nonneg p.a]
  rw [←sub_one_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Circuit.D,add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith only [dil p h,k,sq_abs p.b,abs_nonneg p.b]

def spinCost := Decay.K+1
theorem spinCost_pos : 0<spinCost := by unfold spinCost;linarith only [Decay.K_pos]

theorem circuit_spin (p : Circuit) (i : 0<δ) (v : δ^3=1/p.H) : |p.b|≤spinCost*δ := by
  have h := (Decay.orbit p.ap p.z).1 p.o
  rw [←Radius.size_sq] at h
  change (|p.b|/p.a)^6*p.H^2≤Decay.K*p.a at h
  have t := h.trans (mul_le_of_le_one_right Decay.K_pos.le p.a_le)
  have r := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (le_div_self (abs_nonneg p.b) p.ap p.a_le) 6)
    (sq_nonneg p.H)
  have e : (|p.b|/δ)^6≤Decay.K := by
    rw [div_pow,show δ^6=(δ^3)^2 by ring,v,div_pow,one_pow,one_div,div_inv_eq_mul]
    exact r.trans t
  rw [←div_le_iff₀ i,spinCost]
  by_contra! m
  have j : 1≤|p.b|/δ := by linarith only [m,Decay.K_pos]
  linarith only [pow_le_pow_right₀ j (by decide : 1≤(6:ℕ)),e,m]

end

/-! ## Uniform quadratic bound on the transverse part of the forcing -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}

theorem support_norm (p : Circuit) (h : p.a^2+p.b^2=1) (t : ℝ) :
    ‖p.slow.Y t‖≤Circuit.universal := by
  change ‖p.Y t‖≤_
  rw [Circuit.Y,norm_div,norm_mul,generator_unit h,p.unit,mul_one,div_one]
  apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans Circuit.universal_large)).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re]
  have r := p.load_cap t
  change p.tangential t^2+p.F t^2≤_ at r
  linarith only [r]

theorem position_bound (p : Circuit) (h : p.a^2+p.b^2=1) (t : ℝ) :
    ‖position p t‖≤forceCap := by
  rw [position,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]
  exact div_le_div_of_nonneg_right (support_norm p h t) D_pos.le

def shearCost := spinCost+transverseCost/D^2

theorem tilt (h : p.a^2+p.b^2=1) (i : 0<δ) (v : δ^3=1/p.H) (x : ℝ) :
    |p.b| *|wedge (position p x) (vectorStress p x)|≤shearCost*δ^2 := by
  let q := wedge (position p x) (vectorStress p x)
  have e : q=wedge (p.slow.Y x) (momentum p.slow.W x)/D := by
    unfold q position vectorStress wedge
    rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.div_ofReal_im]
  have b : |p.b| *q^2≤transverseCost/D^2*δ^3 := by
    rw [e,div_pow,←mul_div_assoc,v,mul_one_div,div_right_comm transverseCost]
    exact div_le_div_of_nonneg_right (wedge_bound p h x) (sq_nonneg D)
  change |p.b| *|q|≤_
  apply le_of_mul_le_mul_right _ i
  unfold shearCost
  have j : 0≤|p.b| *(|q|-δ)^2 := by positivity
  nlinarith only [b,j,mul_le_mul_of_nonneg_right (circuit_spin p i v) (sq_nonneg δ),
    mul_pos (div_pos transverseCost_pos (sq_pos_of_pos D_pos)) (pow_pos i 3),
    mul_pos spinCost_pos (pow_pos i 3),congrArg (|p.b| * ·) (sq_abs q)]

end

/-! ## Projected loads in both orientations -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
namespace Placed
variable (m : Placed p d δ s e t)
include m

theorem control_tilt (h : p.a^2+p.b^2=1) (v : δ^3=1/p.H) (x : ℝ) :
    |p.b| *|wedge (d.U x) (d.V x)|≤shearCost*δ^2 := by
  rw [m.U,m.V,show ∀ Z W : ℂ, wedge ((e:ℂ)*Z) W=e*wedge Z W by
    intro Z W
    rw [wedge,wedge,map_mul,Complex.conj_ofReal,mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero],
    abs_mul,m.direction,one_mul]
  exact tilt h (m.cut ▸ d.pos) v _

theorem bounded (h : p.a^2+p.b^2=1) (x : ℝ) : ‖d.U x‖≤forceCap :=
  (m.size x).trans_le (position_bound p h _)

theorem confined (h : p.a^2+p.b^2=1) : Confined d := by
  constructor
  · intro t
    rw [Face.force,norm_mul,m.generator,generator_unit h,one_mul]
    exact m.bounded h t
  rw [m.generator,generator_unit h]
  exact Profile.scale_large

theorem projected (h : p.a^2+p.b^2=1) (v : δ^3=1/p.H) (x : ℝ)
    (c : ‖W‖≤1+forceCap) (k : |p.b| *|wedge (d.U x) W|≤shearCost*δ^2) :
    |pairing W (d.force x-d.U x)|≤
      (spinCost^2*((1+forceCap)*forceCap)+shearCost)*δ^2 := by
  rw [Face.force,m.generator,rotation_pair]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,add_mul]
  refine add_le_add ?_ k
  have a := pow_le_pow_left₀ (abs_nonneg _) (circuit_spin p (m.cut ▸ d.pos) v) 2
  rw [sq_abs,mul_pow] at a
  have u := (pair_abs W (d.U x)).trans
    (mul_le_mul c (m.bounded h x) (norm_nonneg _) (by have := forceCap_pos;positivity))
  exact (mul_le_mul (le_trans (dil p h) a) u (abs_nonneg _) (by positivity)).trans_eq (by ring)
end Placed

end

/-! ## Uniform estimates on every oriented support clock -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}

structure Regulated (d : Face) (δ C : ℝ) : Prop where
  large : 1≤C
  scale : d.κ=δ
  limited : Confined d
  accuracy : ∃ M, Enclosure M ∧ M*pulse d≤C*δ^3
  size : ∀ x, ‖d.U x‖≤C
  error : ∀ x, ‖d.force x-d.U x‖≤C*δ
  column : ∀ x, |pairing (d.U x) (d.force x-d.U x)|≤C*δ^2
  row : ∀ x, |pairing (d.V x) (d.force x-d.U x)|≤C*δ^2

def Common (C : ℝ) : Prop := ∀ (p : Circuit), p.a^2+p.b^2=1 →
    ∀ {d δ s e t}, Placed p d δ s e t → δ^3=1/p.H → Regulated d δ C

theorem common : ∀ᶠ C in atTop, Common C := by
  obtain ⟨M,j⟩ := enclosure
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (M*(√2*omega0)),
    eventually_ge_atTop forceCap,eventually_ge_atTop (2*spinCost*forceCap),
    eventually_ge_atTop (spinCost^2*((1+forceCap)*forceCap)+shearCost)] with C a b c e f
  intro p h d δ s σ t m v
  have w := forceCap_pos
  have i : 0<δ := m.cut ▸ d.pos
  have g := mul_le_mul_of_nonneg_right f (sq_nonneg δ)
  refine ⟨a,m.cut,m.confined h,⟨M,j,?_⟩,fun x => (m.bounded h x).trans c,?_,?_,?_⟩
  · rw [pulse,m.peak,←mul_div_assoc,v,mul_one_div]
    exact div_le_div_of_nonneg_right b p.Hp.le
  · intro x
    rw [Face.force,m.generator]
    have k := mul_le_mul (mul_le_mul_of_nonneg_left (circuit_spin p i v)
      (by norm_num : (0:ℝ)≤2)) (m.bounded h x) (norm_nonneg _) (by have := spinCost_pos;positivity)
    exact (deviation p h _).trans (k.trans (by linarith only [mul_le_mul_of_nonneg_right e i.le]))
  · intro x
    apply (m.projected h v x ((m.bounded h x).trans (by linarith only)) _).trans g
    rw [wedge,mul_comm (conj _),Complex.mul_conj,Complex.ofReal_im,abs_zero,mul_zero]
    have := spinCost_pos
    have := transverseCost_pos
    unfold shearCost
    positivity
  intro x
  apply (m.projected h v x _ (m.control_tilt h v x)).trans g
  rw [d.V_norm]
  linarith only [d.r_le x,w]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.rotation_pair
#print axioms ClosedSimilarity.Limits.Remainders.circuit_spin
#print axioms ClosedSimilarity.Limits.Remainders.support_norm
#print axioms ClosedSimilarity.Limits.Remainders.tilt
#print axioms ClosedSimilarity.Limits.Remainders.Placed.projected
#print axioms ClosedSimilarity.Limits.Remainders.common
