import SolitonClassification.Contact.Differences
import SolitonClassification.Contact.Synchronization
import SolitonClassification.Contact.Projection

/-! Fourteen common points in one chart and the normalization at its initial tangent. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

open Shooting Observation

namespace State
variable {x y : ℝ → State} {μ a b : ℝ} {f : ℝ → ℝ}

/-- Fourteen contacts in a short interval force the whole graph gap
to vanish. The common tangent norm need not be one. -/
theorem fourteen (u : ∀ t∈Icc a b, Regular x t μ)
    (v : ∀ t∈Icc a b, Regular y t μ) (p : 0<μ)
    (e : ∀ t∈Icc a b, (x t).Aligned (y t))
    (g : ∀ t∈Icc a b, HasDerivAt f ((x t).y/(x t).h-(y t).y/(y t).h) t)
    (w : μ*(5/4)*(b-a)<1) (z : Zeros f a b 14) :
    ∀ t∈Icc a b, f t=0 := by
  let slope := fun t => (x t).y/(x t).h-(y t).y/(y t).h
  have eq (t) (ht : t∈Icc a b) :
      slope t=0 ↔ (x t).values (y t) 0=0 := by
    unfold slope
    rw [values,sub_eq_zero,sub_eq_zero]
    exact (e t ht).slope (u t ht).box (v t ht).box
  let P := fun t => (x t).values (y t)
  have h : Chain.Sol 13 a b (field x y μ) P :=
    fun t ht i hi => ((u t ht).rate (v t ht) (e t ht) i hi).hasDerivWithinAt
  have r : Zeros slope a b 13 := z.descend (r:=fun _ => 1)
    (fun t ht => by rw [one_mul];exact g t ht) (fun _ _ => one_ne_zero)
  obtain ⟨l,j,d⟩ := r
  have q : Zeros (fun t => P t 0) a b 13 :=
    ⟨l,j,fun i => ⟨(d i).1,(eq _ (d i).1).mp (d i).2⟩⟩
  obtain ⟨k,_,o⟩ := z
  have c := (o 0).1
  have m := (law u v p).disconjugate (c.1.trans c.2) w h q
  have zero (t) (ht : t∈Icc a b) : slope t=0 := (eq t ht).mpr (m _ ht 0 (by decide))
  intro t ht
  have s := control (s:=k 0) (t:=t) (A:=0) (z:=f) (w:=slope)
    (fun i hi => g i (uIcc_subset_Icc c ht hi))
    (fun i hi => by rw [zero i (uIcc_subset_Icc c ht hi)];simp)
  simpa [(o 0).2] using s

end State

end Explicit

end

section

open Explicit

def orient (r f : ℝ) (z : Index → ℝ) : Explicit.State :=
  ⟨r*z .h, r*z .v,r*f*z .k,f*z .j,r*f*z .w,r*z .u,z .a,f*z .b⟩

namespace Patch
variable {e : ℂ} (A : Patch e) {μ t : ℝ}

def dir := if 0≤A.Z.h e A.s then (1:ℝ) else -1
def read (μ t : ℝ) := orient A.dir A.Z.hand (A.data (μ*A.Z.speed) t)

theorem unit_dir : |A.dir|=1 := by unfold dir;split <;> norm_num

theorem front_bound (a : 16*A.Z.L*A.ℓ≤1) (h : t∈A.domain) :
    7/8≤A.dir*A.H t := by
  have l := A.Z.length_pos
  have k := (A.inside h).1
  have f (x : ℝ) : |-(A.Z.hand*A.Z.m.curve.k x)*A.Z.v e x|≤A.Z.L*2 := by
    rw [abs_mul,abs_neg,abs_mul,A.Z.flip,one_mul]
    exact mul_le_mul (A.Z.cuboid.k x) ((A.Z.v_cap e x).trans A.axis) (abs_nonneg _) l.le
  have j : |A.back t-A.s|≤A.ℓ := abs_le.mpr
    ⟨by linarith only [k.1,A.pos],by linarith only [k.2]⟩
  obtain ⟨v,w⟩ := abs_le.mp ((diff_control (A.Z.dh e) f A.s (A.back t)).trans
    (mul_le_mul_of_nonneg_left j (by positivity)))
  have d := A.start
  simp only [dir,H,Function.comp_apply]
  split
  next u => rw [abs_of_nonneg u] at d;linarith only [d,v,w,a]
  next u => rw [abs_of_neg (lt_of_not_ge u)] at d;linarith only [d,v,w,a]

theorem norm_square (s : ℝ) (μ : ℝ) :
    (A.read μ s).h^2 + (A.read μ s).y^2 = ‖e‖^2 := by
  have i : A.dir^2=1 := by rw [←sq_abs,A.unit_dir,one_pow]
  have r : ‖e*A.Z.T (A.back s)‖=‖e‖ := by rw [norm_mul,A.Z.unit,mul_one]
  simp only [read,orient,data,H,V,Function.comp_apply,Drawing.h,Drawing.v,mul_pow,i,one_mul]
  rw [sq,sq,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,r]

theorem ratio (s μ : ℝ) :
    (A.read μ s).y/(A.read μ s).h=A.V s/A.H s := by
  exact mul_div_mul_left _ _ (abs_pos.mp (by rw [A.unit_dir];norm_num))

end Patch

end

section

namespace Patch
variable {e : ℂ} (A : Patch e) {μ t : ℝ}

theorem six {x D L : ℝ} (k : ℕ) (p : 0<L) (f : 6*L≤D) (u : |x|≤L^k) :
    |x/D^k|≤1/(6:ℝ)^k := by
  have d : 0<D := by linarith only [f,p]
  rw [abs_div,abs_of_pos (pow_pos d _),div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0≤(6:ℝ)^k)).trans
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) f _

theorem safety (a : 16*A.Z.L*A.ℓ≤1) (b : 6*A.Z.L≤μ*A.Z.speed) (h : t∈A.domain) :
    (A.read μ t).Range := by
  have d := A.Z.cuboid
  have p := A.Z.length_pos
  have i : |(1:ℝ)|≤A.Z.L^4 := by rw [abs_one];exact one_le_pow₀ d.one
  refine ⟨A.front_bound a h,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [read,orient,data,abs_mul,A.unit_dir,one_mul]
    exact (A.Z.v_cap e (A.back t)).trans A.axis
  all_goals simp only [read,orient,data,abs_mul,A.unit_dir,A.Z.flip,one_mul]
  · simpa only [pow_one] using six 1 p b (by simpa only [pow_one] using d.k (A.back t))
  · convert six 2 p b (d.v (A.back t)) using 1
    norm_num
  · convert six 3 p b (d.w (A.back t)) using 1
    norm_num
  · convert six 3 p b (d.u (A.back t)) using 1
    norm_num
  · convert six 4 p b i using 1
    norm_num
  · convert six 4 p b d.rot using 1
    norm_num

theorem stream (p : 0<μ) (h : t∈A.domain) (i : Index) :
    HasDerivAt (fun s => A.data (μ*A.Z.speed) s i)
      (μ*(A.H t)⁻¹*flow (1/2) (A.data (μ*A.Z.speed) t) i) t := by
  apply (A.data_rate _ (mul_pos p A.Z.positive) h i).congr_deriv
  have r := A.Z.positive
  have k := A.nonzero h
  field_simp

end Patch

end

end ClosedSimilarity.ShapeMoments.Contact
