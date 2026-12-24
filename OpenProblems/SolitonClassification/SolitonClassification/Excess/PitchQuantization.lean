import SolitonClassification.Excess.SaturatedDiameter

/-! # The three pitch limits and the joint second moment at the leading length threshold -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

def raise (p : Profile) := p.A^((2:ℝ)/3)
def pitch (p : Profile) := π*p.b/4*raise p
def offset (p : Profile) := (initial p).im*raise p
def magnitude (p : Profile) := pitch p^2 + offset p^2
def rootD := D^((1:ℝ)/3)
def cStar := rootD*Cf

theorem rootD_pos : 0<rootD := Real.rpow_pos_of_pos D_pos _
theorem cStar_neg : cStar<0 :=
  mul_neg_of_pos_of_neg rootD_pos (lt_of_le_of_lt Cf_negative (by norm_num))
theorem cStar_sq : 0<cStar^2 := sq_pos_of_ne_zero cStar_neg.ne

theorem unit_eq (p : Profile) :
    rootD=D*unit p^2*raise p := by
  have d := D_pos
  have a := p.Ap
  unfold unit raise rootD
  rw [inv_pow,←Real.rpow_mul_natCast (mul_pos d a).le,Real.mul_rpow d.le a.le]
  have x : (1:ℝ)/3*(↑(2:ℕ):ℝ)=2/3 := by norm_num
  rw [x,mul_inv]
  have k : D^((1:ℝ)/3)*D^((2:ℝ)/3)=D := by
    rw [←Real.rpow_add d];norm_num
  have y := Real.rpow_pos_of_pos d ((2:ℝ)/3)
  have z := Real.rpow_pos_of_pos a ((2:ℝ)/3)
  field_simp
  exact k

theorem centreMass_eq : centreMass=π/(4*D) := by
  rw [centreMass,←D_sq,Real.sqrt_sq D_pos.le]

theorem pitch_eq (p : Profile) :
    pitch p=rootD*(spin (chart p 1 (by norm_num))*centreMass) := by
  rw [unit_eq p,centreMass_eq]
  change _=(D*unit p^2*raise p)*(p.b/unit p^2*(π/(4*D)))
  unfold pitch
  have i := D_pos
  have := unit_pos p
  field_simp

theorem rotated_eq (p : Profile) :
    rotated p*raise p=rootD*kick (chart p 1 (by norm_num)) Ray.center := by
  rw [unit_eq,kick_at]
  have d := D_pos
  have u := unit_pos p
  field_simp

theorem offset_eq (p : Profile) :
    offset p=(rootD*kick (chart p 1 (by norm_num)) Ray.center-
      (4*pitch p/π)*(initial p).re)/p.a := by
  rw [←rotated_eq]
  unfold rotated Profile.D pitch offset
  simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  have d := p.ap
  field_simp [Real.pi_pos.ne']
  ring

end

/-! ## Joint limiting values of normalized pitch and displacement -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

variable {σ τ : ℝ}

structure Choice (P : ℕ → Profile) (σ τ : ℝ) : Prop where
  left : σ^2=1
  right : τ^2=1
  speed : Tendsto (fun n => pitch (P n)) atTop (𝓝 (-((σ+τ)/2)*cStar))
  transverse : Tendsto (fun n => offset (P n)) atTop (𝓝 ((σ-τ)/2*cStar))

namespace Short
variable (g : Short P Y W)
include g

theorem origin : Tendsto (fun n => initial (P n)) atTop (𝓝 0) := by
  have h := ((g.conv.point 0).mul ((Complex.continuous_conj.tendsto _).comp
    (g.conv.value 0))).div_const (D:ℂ)
  rw [g.straight.1,zero_mul,zero_div] at h
  exact h

theorem choice (g' : Balance (endArc P 1 (by norm_num)) σ τ) : Choice P σ τ := by
  have i : Tendsto (fun n => pitch (P n)) atTop (𝓝 (-((σ+τ)/2)*cStar)) := by
    rw [cStar,show -((σ+τ)/2)*(rootD*Cf)=rootD*(-((σ+τ)/2)*Cf) by ring]
    exact (g'.pitch.const_mul rootD).congr fun n => (pitch_eq (P n)).symm
  refine ⟨g'.left,g'.right,i,?_⟩
  have t := (Complex.continuous_re.tendsto _).comp g.origin
  have b := ((g'.offset.const_mul rootD).sub
    (((i.const_mul 4).div_const π).mul t)).div g.dil one_ne_zero
  rw [Complex.zero_re,mul_zero,sub_zero,div_one,
    show rootD*((σ-τ)/2*Cf)=(σ-τ)/2*cStar by unfold cStar;ring] at b
  exact b.congr fun n => (offset_eq (P n)).symm

end Short

theorem joint_limit (i : Tendsto (fun n => (P n).H) atTop atTop)
    (l : Tendsto (fun n => (P n).length) atTop (𝓝 minLength)) :
    ∃ φ, StrictMono φ ∧ ∃ σ τ, Choice (P ∘ φ) σ τ := by
  obtain ⟨φ,h,Y,W,k⟩ := Profile.compact i
  have g : Short (P ∘ φ) Y W := ⟨k,l.comp h.tendsto_atTop⟩
  obtain ⟨ψ,j,σ,τ,b⟩ := g.balance
  exact ⟨φ ∘ ψ,h.comp j,σ,τ,(g.sub j.tendsto_atTop).choice b⟩

namespace Choice
variable (k : Choice P σ τ)
include k

theorem possible : -((σ+τ)/2)*cStar ∈ ({0,cStar,-cStar} : Set ℝ) := by
  rcases cases_sign k.left with rfl|rfl <;> rcases cases_sign k.right with rfl|rfl <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> first
      | left;ring1
      | right;left;ring1
      | right;right;ring1

theorem size : Tendsto (fun n => magnitude (P n)) atTop (𝓝 (cStar^2)) := by
  have i := (k.speed.pow 2).add (k.transverse.pow 2)
  rw [show (-((σ+τ)/2)*cStar)^2+((σ-τ)/2*cStar)^2=cStar^2 by
    linear_combination cStar^2/2*k.left+cStar^2/2*k.right] at i
  exact i

end Choice

end

/-! ## Pitch quantization and the sharp nonvanishing second moment along the whole sequence -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

variable {σ τ : ℝ}

def choices : Set (ℝ × ℝ) :=
  {(cStar,0),(-cStar,0),(0,cStar),(0,-cStar)}

theorem Choice.pair (h : Choice P σ τ) :
    (-((σ+τ)/2)*cStar,(σ-τ)/2*cStar) ∈ choices := by
  rcases cases_sign h.left with rfl|rfl <;> rcases cases_sign h.right with rfl|rfl <;>
    norm_num [choices]

theorem by_choices {E : Type} [PseudoMetricSpace E] {G : Profile → E} {z : E}
    (i : Tendsto (fun n => (P n).H) atTop atTop)
    (l : Tendsto (fun n => (P n).length) atTop (𝓝 minLength))
    (k : ∀ {Q σ τ}, Choice Q σ τ → Tendsto (G ∘ Q) atTop (𝓝 z)) :
    Tendsto (G ∘ P) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε u
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,j,m⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨ψ,b,σ,τ,a⟩ := joint_limit (P:=P ∘ φ) (i.comp j) (l.comp j)
  obtain ⟨n,d⟩ := (Metric.tendsto_nhds.mp (k a) ε u).exists
  exact m (ψ n) d

theorem infimum_zero {E : Type} [PseudoMetricSpace E] {G : ℕ → E} {z : E}
    {I : Set E} (k : Tendsto G atTop (𝓝 z)) (i : z ∈ I) :
    Tendsto (fun n => Metric.infDist (G n) I) atTop (𝓝 0) := by
  have l := k.dist (tendsto_const_nhds (x:=z))
  rw [dist_self] at l
  exact squeeze_zero (fun _ => Metric.infDist_nonneg)
    (fun _ => Metric.infDist_le_dist_of_mem i) l

/-- Formulas (2), (9) and (10) of the logarithmic length manuscript.
The normalization includes both unit dilation and unit generator. -/
theorem quantization (i : Tendsto (fun n => (P n).H) atTop atTop)
    (l : Tendsto (fun n => (P n).length) atTop (𝓝 minLength)) :
    Tendsto (fun n => Metric.infDist (pitch (P n)) {0,cStar,-cStar}) atTop (𝓝 0) ∧
    Tendsto (fun n => Metric.infDist (pitch (P n),offset (P n)) choices) atTop (𝓝 0) ∧
    Tendsto (fun n => magnitude (P n)) atTop (𝓝 (cStar^2)) ∧ 0<cStar^2 := by
  refine ⟨by_choices (G:=fun p => Metric.infDist (pitch p) {0,cStar,-cStar}) i l ?_,
    by_choices (G:=fun p => Metric.infDist (pitch p,offset p) choices) i l ?_,
    by_choices (G:=magnitude) i l ?_,cStar_sq⟩
  · exact fun h => infimum_zero h.speed h.possible
  · exact fun h => infimum_zero (h.speed.prodMk_nhds h.transverse) h.pair
  · exact fun h => h.size

theorem quantization_A (i : Tendsto (fun n => (P n).A) atTop atTop)
    (l : Tendsto (fun n => (P n).c.period/(P n).A) atTop (𝓝 minLength)) :
    Tendsto (fun n => Metric.infDist (π*(P n).b/4*(P n).A^((2:ℝ)/3)) {0,cStar,-cStar})
        atTop (𝓝 0) ∧
    Tendsto (fun n => (π*(P n).b/4*(P n).A^((2:ℝ)/3))^2 +
      ((initial (P n)).im*(P n).A^((2:ℝ)/3))^2) atTop (𝓝 (cStar^2)) := by
  have h := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp i).congr (fun n => (P n).A_sq)
  have r := quantization (P:=P) h l
  exact ⟨r.1,r.2.2.1⟩

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.pitch_eq
#print axioms ClosedSimilarity.Limits.Excess.offset_eq
#print axioms ClosedSimilarity.Limits.Excess.cStar_sq
#print axioms ClosedSimilarity.Limits.Excess.joint_limit
#print axioms ClosedSimilarity.Limits.Excess.Choice.size
#print axioms ClosedSimilarity.Limits.Excess.Choice.pair
#print axioms ClosedSimilarity.Limits.Excess.quantization
#print axioms ClosedSimilarity.Limits.Excess.quantization_A
