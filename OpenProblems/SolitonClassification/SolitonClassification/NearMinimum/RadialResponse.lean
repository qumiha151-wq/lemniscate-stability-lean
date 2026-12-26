import SolitonClassification.NearMinimum.RadialResidual

/-! # The two radii, common pitch and relative angle detect every normalized pair -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
variable {β L : ℝ}


namespace Aligned
variable (p : Aligned d R w z σ q B 0 0)
include p

theorem spin_cost :
    Tendsto (fun n => (z.b n-w.b n)/d n*scale (w.duration n)^2) atTop (𝓝 0) := by
  have k := p.speeds.scaled.real.mul p.radii.spin_ratio.left
  rw [zero_mul] at k
  refine k.congr' ?_
  filter_upwards [p.radii.far.eventually (eventually_gt_atTop 0)] with n i
  have a := Real.rpow_pos_of_pos i ((2:ℝ)/3)
  unfold respeed Family.duration
  field_simp

theorem tiny :
    ∃ C>0, ∀ᶠ n in atTop, Tiny (w.f n) (z.f n) (stretch w z n) (d n)
      (w.a n) (w.b n) (z.a n) (z.b n) (w.duration n) C := by
  obtain ⟨H,y,k⟩ := p.data
  have a := p.rate.abs
  rw [mul_zero,zero_div,abs_zero] at a
  have b := a.mul_const H
  rw [zero_mul] at b
  have h : (0:ℝ)<1/1000 := by norm_num
  refine ⟨H,y,?_⟩
  filter_upwards [k,a.eventually_lt_const h,b.eventually_lt_const h,
    p.spin_cost.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/1000),
    p.right.rotation.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1),
    p.left.section_data,p.right.section_data] with n m f g s i u v
  refine ⟨m,f.le,g.le,s.le,i.le,?_,?_⟩
  · intro t j
    obtain ⟨x,y,z,r⟩ := u.small _ j
    have e := small_level p.left.small.2
    exact ⟨x.trans e,y.trans e,z.trans e,r.trans e⟩
  intro t j
  obtain ⟨x,y,z,_⟩ := v.small _ (carries u.positive m.pos.le j)
  have e := small_level p.right.small.2
  exact ⟨x.trans e,y.trans (e.trans (by norm_num)),z.trans (e.trans (by norm_num))⟩

end Aligned
end Compare
end Passage

end

/-! ## Strict gain on the bounded initial interval -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
variable {β L : ℝ}

theorem uniformly_small {u : ℕ → ℝ → ℝ} {M : ℝ} (h : 0<ε)
    (k : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℕ → ℝ, (∀ n, t n∈Icc 0 M) →
      ∀ x∈Icc 0 M, Tendsto t atTop (𝓝 x) → Tendsto (fun n => u (φ n) (t n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x∈Icc 0 M, u n x≤ε := by
  by_contra p
  rw [not_eventually] at p
  obtain ⟨j,i,v⟩ := extraction_of_frequently_atTop p
  push Not at v
  choose t a b using v
  obtain ⟨x,g,l,m,c⟩ := isCompact_Icc.tendsto_subseq a
  obtain ⟨n,w⟩ := ((k _ (i.comp m) _ (fun n => a (l n)) _ g c).eventually_lt_const h).exists
  exact (b (l n)).not_ge w.le

namespace Aligned
variable (p : Aligned d R w z σ q B 0 0)
include p

theorem early_small (a : Front d w z X) (h : Center.Straight.Flat (unpack X)) (i : 0≤x) :
    ∀ᶠ n in atTop, Capped (jump d w z n) (envelope (w.duration n)) 0 x (1/2) := by
  have e := mul_pos (by norm_num : (0:ℝ)<1/2) (tail_pos i)
  have v : ∀ᶠ n in atTop, ∀ t∈Icc 0 x, √((jump d w z n).size t)≤1/2*tail x := by
    refine uniformly_small e ?_
    intro j k u g t y b
    have i := k.tendsto_atTop
    have m := Windows.Limit.moving (Windows.Limit.sub a i) b (by
      filter_upwards [(p.left.long.comp i).eventually (eventually_ge_atTop x)] with n m
      exact ⟨(g n).1,(g n).2.trans m⟩)
    have r := ((((m.apply_nhds 0).pow 2).add ((m.apply_nhds 1).pow 2)).add
      ((m.apply_nhds 2).pow 2)).sqrt
    obtain ⟨s,o,l⟩ := h t y.1
    simp only [unpack] at s o l
    simp only [s,o,l,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_zero] at r
    exact r
  filter_upwards [v,p.left.long.eventually (eventually_ge_atTop x)] with n k l t g
  exact (k _ g).trans (mul_le_mul_of_nonneg_left ((tail_anti g.1 g.2).trans
    (left_bound ⟨g.1,g.2.trans l⟩)) (by norm_num))

end Aligned
end Compare
end Passage

end

/-! ## No loss of normalized size between the two time windows -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
variable {β L : ℝ}


namespace Aligned
variable (p : Aligned d R w z σ q B 0 0)
include p

theorem end_small (e : 0<ε) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ t∈Icc 0 M, |(jump d w z n).G (w.duration n-t)|≤ε := by
  obtain ⟨v,g,_⟩ := p.left.at_exit
  apply uniformly_small e
  intro j k u i y h a
  have m := (p.sub k.tendsto_atTop).terminal_window g a.neg (neg_nonpos.mpr h.1)
    (Eventually.of_forall fun n => neg_nonpos.mpr (i n).1)
  rw [mul_zero,zero_div,zero_mul,zero_smul] at m
  have b := (m.apply_nhds 3).abs
  rw [Pi.zero_apply,abs_zero] at b
  exact b

theorem axial_late (e : 0<ε) :
    ∃ x, Late x ∧ ∀ᶠ n in atTop, ∀ t∈Icc x (w.duration n), |(jump d w z n).G t|≤ε := by
  obtain ⟨M,_,g⟩ := p.interior e
  obtain ⟨s,h⟩ := late_exists
  have l := le_max_left s M
  have m := le_max_right s M
  refine ⟨max s M,⟨h.nn.trans l,fun _ i => h.clock _ (l.trans i),
    fun _ i => h.position _ (l.trans i)⟩,?_⟩
  filter_upwards [g,p.end_small e M] with n a b t j
  rcases le_total M (w.duration n-t) with i|i
  · exact (a _ (m.trans j.1) i).le
  simpa only [sub_sub_cancel] using b _ ⟨sub_nonneg.mpr j.2,i⟩

/-- A normalized maximum cannot hide at an intermediate scale. -/
theorem strict (f : Front d w z X) (a : Center.Straight.Flat (unpack X)) :
    ∀ᶠ n in atTop, Capped (jump d w z n) (envelope (w.duration n)) 0 (w.duration n) (1/2) := by
  obtain ⟨C,c,k⟩ := p.tiny
  obtain ⟨x,h,m⟩ := p.axial_late (by positivity : 0<(1/1000)/C)
  filter_upwards [k,m,p.left.long.eventually (eventually_ge_atTop x),p.exact,
    p.early_small f a h.nn] with n d e i g l
  exact d.squeeze h i (fun _ j => (le_div_iff₀ c).mp (e _ j)) g.2.1 l

end Aligned
end Compare
end Passage

end

/-! ## The four radial responses cannot all cancel -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}
def Below (d R : ℕ → ℝ) (w z : Family) (n : ℕ) :=
  |(z.R n/R n-w.R n/R n)/d n|≤1/2 ∧
  |(respeed R z.b n-respeed R w.b n)/d n|≤1/2 ∧
  Capped (jump d w z n) (envelope (w.duration n)) 0 (w.duration n) (1/2)

theorem Aligned.below (p : Aligned d R w z σ q B 0 0) (f : Front d w z X)
    (a : Center.Straight.Flat (unpack X)) :
    ∀ᶠ n in atTop, Below d R w z n := by
  have i : |(0:ℝ)| < 1/2 := by norm_num
  filter_upwards [p.strict f a,p.radii.ratio.real.abs.eventually_lt_const i,
    p.speeds.scaled.real.abs.eventually_lt_const i] with _ h j k
  exact ⟨j.le,k.le,h⟩

structure Normalized (d R : ℕ → ℝ) (w z w' z' : Family) (σ τ q B U V K : ℝ) : Prop
    extends Coupled d R w z w' z' σ τ q B U V K where
  positive : ∀ᶠ n in atTop, 0<d n
  maximal : ∀ᶠ n in atTop, ¬(Below d R w z n ∧ Below d R w' z' n)

namespace Normalized
variable (p : Normalized d R w z w' z' σ τ q B U V K)
include p

theorem sub (i : Tendsto φ atTop atTop) :
    Normalized (d ∘ φ) (R ∘ φ) (w.sub φ) (z.sub φ) (w'.sub φ) (z'.sub φ) σ τ q B U V K :=
  ⟨p.toCoupled.sub i,i.eventually p.positive,i.eventually p.maximal⟩

theorem distinct (a : Front d w z X) (b : Front d w' z' Y)
    (u : Tendsto (Center.angle (unpack X)) atTop (𝓝 L))
    (v : Tendsto (Center.angle (unpack Y)) atTop (𝓝 L')) :
    ¬(U=0 ∧ V=0 ∧ K=0 ∧ L=L') := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨_,h,k⟩ := p.rigid a b u v
  obtain ⟨_,m,i,j⟩ := (p.maximal.and ((p.plus.below a h).and (p.minus.below b k))).exists
  exact m ⟨i,j⟩

theorem response :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ θ θ' L L',
      Vary (d ∘ φ) (w.angle ∘ φ) (z.angle ∘ φ) θ L ∧
      Vary (d ∘ φ) (w'.angle ∘ φ) (z'.angle ∘ φ) θ' L' ∧
      ¬(U=0 ∧ V=0 ∧ K=0 ∧ L=L') := by
  obtain ⟨j,i,X,Y,a,b⟩ := p.extract
  have k := p.sub i.tendsto_atTop
  obtain ⟨L,u⟩ := Center.angle_limit (k.plus.straight a)
  obtain ⟨L',v⟩ := Center.angle_limit (k.minus.straight b)
  obtain ⟨θ,h⟩ := k.plus.angle_vary a u
  obtain ⟨θ',g⟩ := k.minus.angle_vary b v
  exact ⟨j,i,θ,θ',L,L',h,g,k.distinct a b u v⟩

end Normalized
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.tiny
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.early_small
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.axial_late
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.strict
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Normalized.distinct
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Normalized.response
