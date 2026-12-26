import SolitonClassification.NearMinimum.PhasePropagation

/-! # Responses of the three dimensional endpoint quantities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {U' B L L' θ θ' : ℝ} {F' G' : ℕ → Arc}
variable {s r' s' x y x' y' : ℕ → ℝ}

def Banded (k b : ℕ → ℝ) (σ : ℝ) (F : ℕ → Arc) :=
  ∃ C, ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ t∈Icc a (b n), Region C (k n) σ t (F n)

theorem Region.mono {k : ℝ} {f : Arc} (m : Region C k σ t f) (h : C≤D) :
    Region D k σ t f :=
  ⟨m.law,m.cont,m.amp.trans h,m.inv.trans h,m.longitudinal.trans h,m.across.trans h,
    m.impact.trans h,m.phase.trans h⟩

theorem size_of_vary (h : Vary d x y U K) :
    ∃ C, ∀ᶠ n in atTop, Size C (d n) (x n) (y n) := by
  let C := max (|U|+1) (|K|+1)
  have a : |U|<C := lt_max_of_lt_left (by linarith)
  have c : |K|<C := lt_max_of_lt_right (by linarith)
  refine ⟨C,?_⟩
  filter_upwards [h.left.abs.eventually_lt_const a,h.right.abs.eventually_lt_const a,
    h.real.abs.eventually_lt_const c] with _ u v w
  exact ⟨u.le,v.le,w.le⟩

theorem inverse_near_one (p : Tendsto x atTop (𝓝 1)) :
    ∀ᶠ n in atTop, (x n)⁻¹≤2 := by
  have k := p.inv₀ one_ne_zero
  rw [inv_one] at k
  exact (k.eventually_lt_const one_lt_two).mono fun _ i => i.le

/-- The start data refer to fixed phase times and to individual, unperturbed
wave bounds. No uniform divided difference estimate is assumed. -/
structure Trial (H σ : ℝ) (k b d : ℕ → ℝ) (F G : ℕ → Arc) (B U K : ℝ) : Prop where
  high : 0<H
  crest : σ^2=1
  slow : Tendsto k atTop (𝓝 0)
  long : Tendsto b atTop atTop
  tip : ∀ᶠ n in atTop, 0<k n ∧ k n*b n=H
  left : Banded k b σ F
  right : Banded k b σ G
  inlet : Entry d F G
  power : Vary d (fun n => (F n).P) (fun n => (G n).P) 1 (-(4*U/3))
  pitch : Vary d (fun n => (F n).B) (fun n => (G n).B) B K
  real : Vary d (fun n => (F n).a) (fun n => (G n).a) 1 0
  vertical : Tendsto (fun n => (F n).W (b n)) atTop (𝓝 0)

namespace Trial
variable (p : Trial H σ k b d F G B U K)
include p

theorem travel : Travel H σ k b d F G := by
  obtain ⟨A,l⟩ := p.left
  obtain ⟨E,r⟩ := p.right
  obtain ⟨M,m⟩ := size_of_vary p.power
  obtain ⟨N,g⟩ := size_of_vary p.pitch
  obtain ⟨L,v⟩ := size_of_vary p.real
  let T := max 2 (max H (max A (max E (max M (max N L)))))
  have j : 2≤T := le_max_left ..
  refine ⟨p.high,p.crest,p.slow,p.long,p.tip,sweep (lt_of_lt_of_le (by norm_num) j) p.long p.inlet ?_,
    p.inlet.mass,p.inlet.along,p.inlet.impact⟩
  filter_upwards [eventually_ge_atTop 1,l,r] with a i x y
  filter_upwards [p.tip,m,g,v,p.power.left.eventually_const_lt zero_lt_one,
    inverse_near_one p.real.left,inverse_near_one p.real.right,x,y] with n u w f e h q o s z t d
  exact ⟨j,by unfold T;simp,i.trans d.1,(mul_le_mul_of_nonneg_left d.2 u.1.le).trans_eq u.2,
    u.1,p.crest,(s t d).mono (by unfold T;simp),(z t d).mono (by unfold T;simp),h,
    w.mono (by unfold T;simp),f.mono (by unfold T;simp),e.mono (by unfold T;simp),
    q.trans j,o.trans j⟩

end Trial
end Cubic

end

/-! ## Terminal amplitude and transverse bounds from the region estimates -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {U' B L L' θ θ' : ℝ} {F' G' : ℕ → Arc}
variable {s r' s' x y x' y' : ℕ → ℝ}
namespace Trial
variable (p : Trial H σ k b d F G B U K)
include p

theorem coupled : Run k b (delta d F G Arc.m) (delta d F G Arc.W) (4*U/3) := by
  apply p.travel.transit
  have v := p.power.real.neg
  rw [neg_neg] at v
  exact v.congr fun _ => by unfold Cubic.inlet;ring

theorem side (j : U=0) : Run k b (fun _ _ => 0) (delta d F G Arc.J) K := by
  have v := (p.power.mul p.pitch).real
  rw [j,mul_zero,zero_div,neg_zero,zero_mul,zero_add,one_mul] at v
  exact p.travel.torque v

theorem endpoint :
    ∃ C>0, ∀ᶠ n in atTop, Region C (k n) σ (b n) (F n) := by
  obtain ⟨A,l⟩ := p.left
  obtain ⟨a,v⟩ := l.exists
  refine ⟨max 1 A,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [v,p.long.eventually (eventually_ge_atTop a)] with n z h
  exact (z _ (right_mem_Icc.mpr h)).mono (le_max_right ..)

theorem amplitudes : ∃ c C, 0<c ∧ ∀ᶠ n in atTop,
    c≤(F n).m (b n) ∧ |(F n).m (b n)|≤C := by
  obtain ⟨A,l,u⟩ := p.endpoint
  refine ⟨A⁻¹^3,A^3,by positivity,?_⟩
  filter_upwards [u] with n h
  have i : A⁻¹≤(F n).A (b n) := by
    simpa using inv_anti₀ (inv_pos.mpr h.law.amp) h.inv
  rw [Arc.m,abs_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) i 3,pow_le_pow_left₀ (abs_nonneg _) h.amp 3⟩

theorem impacts : ∃ C, ∀ᶠ n in atTop, |(F n).impact (b n)|≤C := by
  obtain ⟨C,i,h⟩ := p.travel.band
  obtain ⟨R,m,l⟩ := uniform_errors C
  obtain ⟨a,j⟩ := h.exists
  refine ⟨C+R,?_⟩
  filter_upwards [j,p.long.eventually (eventually_ge_atTop a),
    p.long.eventually (eventually_ge_atTop 1)] with n x v y
  have u := x _ (right_mem_Icc.mpr v)
  have z := scaled u.pos (l u.close).jump.left 2
  rw [←u.joint.left.impact] at z
  have o : |(F n).J (b n)|≤C := u.close.J.left
  rw [←sub_sub_cancel ((F n).J (b n)) ((F n).impact (b n))]
  exact (abs_sub ..).trans (add_le_add o (z.trans
    (div_le_self m.le (one_le_pow₀ y))))

end Trial
end Cubic

end

/-! ## Signs of the three dimensional endpoint differences -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {U' B L L' θ θ' : ℝ} {F' G' : ℕ → Arc}
variable {s r' s' x y x' y' : ℕ → ℝ}

def out (b r : ℕ → ℝ) (F : ℕ → Arc) (h : Arc → ℝ → ℝ) (n : ℕ) :=
  r n*h (F n) (b n)
def change (d x y : ℕ → ℝ) (n : ℕ) := (y n-x n)/d n
def sideScale (F : ℕ → Arc) (n : ℕ) := (F n).P⁻¹

theorem product (d b r s : ℕ → ℝ) (F G : ℕ → Arc) (h : Arc → ℝ → ℝ) (n : ℕ) :
    s n*endValue b (delta d F G h) n+change d r s n*h (F n) (b n)=
      change d (out b r F h) (out b s G h) n := by
  unfold endValue delta diff change out
  ring

namespace Trial
variable (p : Trial H σ k b d F G B U K)
include p

theorem support (l : Vary d r s 1 U) :
    Response U (change d (out b r F Arc.m) (out b s G Arc.m)) := by
  obtain ⟨_,_,a,h⟩ := p.amplitudes
  exact (p.coupled.amplitude l.right l.real a h).congr
    (Eventually.of_forall (product d b r s F G Arc.m))

theorem longitudinal (l : Vary d r s 1 U) :
    Response U (change d (out b r F Arc.W) (out b s G Arc.W)) := by
  have x := l.real.mul p.vertical
  rw [mul_zero] at x
  exact (p.coupled.longitudinal.perturb l.right x).congr
    (Eventually.of_forall (product d b r s F G Arc.W))

theorem raw (h : U=0) : Response K (endValue b (delta d F G Arc.impact)) := by
  have x := (p.travel.impact.terminal p.long).neg
  rw [neg_zero] at x
  refine ((p.side h).response.perturb (tendsto_const_nhds (x:=(1:ℝ))) x).congr ?_
  filter_upwards with n
  simp only [endValue,Pi.sub_apply]
  ring

theorem transverse (h : U=0) :
    Response K (change d (out b (sideScale F) F Arc.impact)
      (out b (sideScale G) G Arc.impact)) := by
  have y := p.power.inv one_ne_zero
  rw [h,mul_zero,zero_div,neg_zero,zero_mul,inv_one] at y
  obtain ⟨_,j⟩ := p.impacts
  have i := vanish_mul y.real j
  exact ((p.raw h).perturb y.right i).congr
    (Eventually.of_forall (product d b (sideScale F) (sideScale G) F G Arc.impact))

end Trial
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.travel
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.coupled
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.side
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.amplitudes
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.impacts
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.support
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.longitudinal
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Trial.transverse
