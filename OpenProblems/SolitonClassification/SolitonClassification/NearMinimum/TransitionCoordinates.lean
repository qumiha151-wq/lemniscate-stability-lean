import SolitonClassification.NearMinimum.UniformRadialData

/-! # Exact conversion between the radial and wave coordinates -/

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
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}

def site (p : Profile) (e t : ℝ) := clock p e t+(e+1)/2*p.c.period
def run (p : Profile) (x e t : ℝ) := e*(site p e t-x)
def start := -(ρ/2)

theorem start_neg : start<0 := neg_lt_zero.mpr (_root_.half_pos ρ_pos)
theorem start_big : -1<start := by unfold start ρ;norm_num

theorem right (p : Profile) (t : ℝ) : site p 1 t=clock p 1 t+p.c.period := by
  unfold site;ring

theorem left (p : Profile) (t : ℝ) : site p (-1) t=clock p (-1) t := by
  unfold site;ring

theorem place (i : e^2=1) (p : Profile) (x t : ℝ) :
    base x e (run p x e t)=site p e t := by
  rw [base,run,←mul_assoc,←sq,i,one_mul,add_sub_cancel]

theorem radial_start (i : e^2=1) (j : x∈core p) : 0≤run p x e start := by
  rw [run]
  rcases cases_sign i with rfl|rfl
  · rw [right,one_mul]
    exact sub_nonneg.mpr j.2
  rw [left,neg_one_mul,neg_sub]
  exact sub_nonneg.mpr j.1

theorem early (i : e^2=1) (j : x∈core p) (h : s∈Icc 0 (run p x e start)) :
    base x e s ∈ core p := by
  rcases cases_sign i with rfl|rfl
  · rw [run,right,one_mul] at h
    exact ⟨j.1.trans (le_add_of_nonneg_right (by rw [one_mul];exact h.1)),
      (show x+1*s≤tail p by rw [one_mul];exact add_le_of_le_sub_left h.2)⟩
  rw [run,left,neg_one_mul,neg_sub] at h
  change head p≤x+ -1*s ∧ x+ -1*s≤tail p
  have a : s≤x-head p := h.2
  constructor <;> linarith only [a,h.1,j.2]

theorem run_diff (p : Profile) (i : e^2=1) (x s t : ℝ) :
    run p x e t-run p x e s=D*p.A*(t-s) := by
  unfold run site clock Profile.arcAt parameter
  linear_combination D*p.A*(t-s)*i

theorem increasing (p : Profile) (i : e^2=1) (x : ℝ) : StrictMono (run p x e) := by
  intro s t h
  rw [←sub_pos,run_diff p i]
  exact mul_pos (mul_pos D_pos p.Ap) (sub_pos.mpr h)
end Radial

end

/-! ## Conversion from the diameter chart to outward distance and the physical similarity scale -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}

theorem run_eq (p : Profile) (x e t : ℝ) :
    run p x e t/(D*p.A)=e*(parameter e t+(e+1)/2*p.length-atSlow p x)/D := by
  have a := p.Ap
  have w := D_pos
  rw [run,site,clock,Profile.arcAt,Profile.length,atSlow]
  field_simp
  ring

theorem run_factor (h : MarkedReturn P Y W y) (i : e^2=1) (k : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => run (P n) (y n) e (u n)/(D*(P n).A)) atTop (𝓝 (1+t)) := by
  simp only [run_eq]
  have a := ((((parameter_c e).tendsto _).comp k).add
    (h.short.length.const_mul ((e+1)/2))).sub h.center_limit
  have z := (a.const_mul e).div_const D
  rw [show e*(parameter e t+(e+1)/2*minLength-middle)/D=1+t by
    rw [div_eq_iff D_pos.ne',parameter,minLength,middle]
    linear_combination (D*t+D)*i] at z
  exact z

theorem run_top (h : MarkedReturn P Y W y) (i : e^2=1) (k : Tendsto u atTop (𝓝 t)) (a : -1<t) :
    Tendsto (fun n => run (P n) (y n) e (u n)) atTop atTop :=
  ((run_factor h i k).pos_mul_atTop (by linarith only [a]) (h.small.high.const_mul_atTop D_pos)).congr
    fun n => div_mul_cancel₀ _ (mul_pos D_pos (P n).Ap).ne'

theorem scaling (h : MarkedReturn P Y W y) (i : e^2=1)
    (k : Tendsto u atTop (𝓝 t)) (l : -1<t) :
    Tendsto (fun n => shrink (run (P n) (y n) e (u n))/Excess.unit (P n)) atTop (𝓝 (shrink t)) := by
  have a := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (h.small.high.const_mul_atTop D_pos)).add (run_factor h i k)
  rw [zero_add] at a
  have p : 0<1+t := by linarith
  have b := (a.rpow_const (p:=(1:ℝ)/3) (Or.inl p.ne')).inv₀ (Real.rpow_pos_of_pos p _).ne'
  apply b.congr'
  filter_upwards [(run_top h i k l).eventually_ge_atTop 0] with n w
  rw [←add_div,Real.div_rpow (by linarith only [w]) (mul_pos D_pos (P n).Ap).le,
    shrink,Excess.unit,inv_div_inv,inv_div]

theorem equivalent (h : MarkedReturn P Y W y) (i : e^2=1)
    (k : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => shrink (run (P n) (y n) e (u n))/Excess.unit (P n)) atTop (𝓝 1) := by
  simpa [shrink] using scaling h i k (by norm_num)
end Radial

end

/-! ## The radial jet in the end chart before and at the departure -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}

def read (p : Profile) (x e t : ℝ) := scaled p x e (run p x e t)
theorem twice (u v : ℝ) (z : Vector4) :
    rescale u (rescale v z)=rescale (u*v) z := by
  funext j
  fin_cases j <;> simp [rescale] <;> ring

theorem at_site (p : Profile) (i : e^2=1) (t : ℝ) :
    jet p (site p e t)=jet p (clock p e t) := by
  rcases cases_sign i with rfl|rfl
  · rw [right,jet_periodic]
  rw [left]

theorem read_eq (p : Profile) (i : e^2=1) (x t : ℝ) :
    read p x e t=rescale (shrink (run p x e t)/Excess.unit p) (sample p e t) := by
  have a := unit_pos p
  rw [read,scaled,place i,at_site _ i,sample,twice,
    show shrink (run p x e t)/Excess.unit p*(e*Excess.unit p)=e*shrink (run p x e t)
      by field_simp];rfl

theorem convert_limit (h : MarkedReturn P Y W y) (i : e^2=1)
    (k : Tendsto u atTop (𝓝 t)) (l : -1<t)
    (a : Tendsto (fun n => sample (P n) e (u n)) atTop (𝓝 v)) :
    Tendsto (fun n => read (P n) (y n) e (u n)) atTop (𝓝 (rescale (shrink t) v)) :=
  ((scale_continuous.tendsto _).comp ((scaling h i k l).prodMk_nhds a)).congr
    (fun _ => (read_eq _ i _ _).symm)

theorem incoming (h : MarkedReturn P Y W y) (i : e^2=1)
    (k : Tendsto u atTop (𝓝 t)) (l : t∈Ico start 0) :
    Tendsto (fun n => read (P n) (y n) e (u n)) atTop (𝓝 Spiral.axis) := by
  have r := start_big.trans_le l.1
  have a := convert_limit h i k r ((h.short.front i).straight l k)
  have c : shrink t ^ 3*(1+t)=1 := by
    rw [shrink,inv_pow,←Real.rpow_mul_natCast (by linarith : 0≤1+t)]
    norm_num
    exact inv_mul_cancel₀ (by linarith)
  have b : rescale (shrink t) ![0,0,0,1+t]=Spiral.axis := by
    funext j
    fin_cases j <;> simp [rescale,Spiral.axis,c]
  rwa [b] at a

theorem terminal (h : MarkedReturn P Y W y) (i : e^2=1)
    (k : Tendsto u atTop (𝓝 0)) (a : Tendsto (fun n => sample (P n) e (u n)) atTop (𝓝 v)) :
    Tendsto (fun n => read (P n) (y n) e (u n)) atTop (𝓝 v) := by
  have b : rescale (shrink 0) v=v := by
    funext j
    fin_cases j <;> simp [shrink,rescale]
  simpa only [b] using convert_limit h i k (by norm_num) a

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.place
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.early
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.increasing
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.run_factor
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.run_top
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.equivalent
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.read_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.convert_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.incoming
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.terminal
