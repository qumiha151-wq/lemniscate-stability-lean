import LengthGrowth.LongChords.BendingGradient

/-! # The bending coordinate and the phase length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}
variable {T R L : ℝ → ℝ → ℝ} {Z : ℝ → Slice P}

structure Component (a b : ℝ) (G : Set ℝ) (X : ℝ → ℝ → ℝ) : Prop where
  vertical : regular a b X
  trace : Derivative a b X
  diff : ∀ t∈G,Differentiable ℝ (X t)
  space : Spatial 1 G (gradient X)

theorem component (w : Clock a b G D N) (u : Change P c d a b G A J V W M)
    (m : ContinuousOn M (Icc a b)) (v : Strong P a b G V) (j : Strong P a b G W)
    (k : ∀ t∈G,Differentiable ℝ (X t)) (r : Spatial P G (gradient X))
    (l : Strong P a b G (gradient X)) (z : ∀ t∈G,∀ x,|gradient X t x|≤d)
    (e : regular a b (pull A X)) : Component a b G (pull A X) := by
  let f := normAt V W
  let g t x := M t*(f t x*gradient X t x)
  have a₁ := u.left.rad u.right
  have a₂ := Strong.rad w u.period u.left u.right v j
  have h (s) (i : s∈G) (x) : |f s x|≤d := by
    rw [abs_of_nonneg (show 0≤f s x from Real.sqrt_nonneg _)]
    exact u.size _ i _
  have o := Strong.mul w u.period u.positive a₁ r a₂ l h z
  have o' : Spatial P G g := (a₁.mul r).scalar M
  have b₁ : Strong 1 a b G (pull A g) :=
    u.chart.compose w o' (o.action (a₁.mul r) m)
  have b₂ := u.chart.spatial o'
  have b₃ (s) (i : s∈G) (x) : HasDerivAt (pull A X s) (pull A g s x) x := by
    have e := Chain u.chart k i x
    rw [u.jac _ i,show gradient X s (A s x)*(M s*normAt V W s (A s x))=pull A g s x by
      change _=M s*(normAt V W s (A s x)*gradient X s (A s x))
      ring] at e
    exact e
  have q (t) (i : t∈G) : gradient (pull A X) t=pull A g t := funext fun x => (b₃ t i x).deriv
  refine ⟨e,recognized w b₁ b₂ e b₃,fun t i x => (b₃ t i x).differentiableAt,?_,?_⟩
  · intro t i
    rw [q t i]
    exact b₂.cont _ i
  · intro t i
    rw [q t i]
    exact b₂.loop _ i

theorem norm_left (x y) : |x|≤radius x y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)
theorem norm_right (x y) : |y|≤radius x y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Pullback
end Phase

end

/-! ## Statistics of the recovered derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}
variable {T R L : ℝ → ℝ → ℝ} {Z : ℝ → Slice P}

open Recovery Recovery.Evolution Recovery.Evolution.Sequence Recovery.Planar
variable {F H : ℕ → ℝ → ℝ → ℝ}

def Uniform (a b : ℝ) (G : Set ℝ) (F : ℕ → ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℝ) :=
  (∀ x∈Icc 0 1,TendstoUniformlyOn (fun n t => F n t x) (fun t => X t x) atTop (Icc a b)) ∧
  (∀ t∈G,TendstoUniformlyOn (fun n => F n t) (X t) atTop (Icc 0 3))

theorem Component.profile (u : Component a b G X) (w : Clock a b G D N)
    (h : Uniform a b G F X) : Profile a b F X (gradient X) := by
  refine ⟨h.1,u.vertical,fun t i => u.trace.sq _ (Ioo_subset_Icc_self i),
    fun t i => u.trace.integral _ (Ioo_subset_Icc_self i),?_,?_⟩
  · refine ((u.trace.cont.norm.pow 2).mono Ioo_subset_Icc_self).congr ?_
    exact fun t i => (IntervalTests.norm_sq (u.trace.sq _ (Ioo_subset_Icc_self i))).symm
  · filter_upwards [w.full] with t i
    intro v
    have r := i v
    exact ⟨X t,gradient X t,h.2 _ r,u.space.cont _ r,u.space.loop _ r,
      fun x => (u.diff t r x).hasDerivAt,rfl⟩

def measured (X Y : ℝ → ℝ → ℝ) (t : ℝ) :=
  total (rad (gradient X t) (gradient Y t))

theorem measured_continuous (u : Derivative a b X) (v : Derivative a b Y) :
    ContinuousOn (measured X Y) (Icc a b) := by
  intro t i
  apply Metric.tendsto_nhds.mpr
  intro ε k
  filter_upwards [eventually_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (u.cont _ i) _ (half_pos k),
    Metric.tendsto_nhds.mp (v.cont _ i) _ (half_pos k)] with s j l m
  have e := length_error (f:=gradient X s) (g:=gradient Y s) (u:=gradient X t)
    (v:=gradient Y t) ⟨u.sq s j,v.sq s j⟩ ⟨u.sq t i,v.sq t i⟩
  unfold err at e
  rw [←metric_gap zero_lt_one (u.sq s j) (u.sq t i),
      ←metric_gap zero_lt_one (v.sq s j) (v.sq t i)] at e
  rw [Real.dist_eq]
  have r := add_le_add (pow_le_pow_left₀ dist_nonneg l.le 2)
    (pow_le_pow_left₀ dist_nonneg m.le 2)
  unfold measured
  apply abs_lt.mpr
  constructor <;> nlinarith only [k,e.trans r]

end Pullback
end Phase

end

/-! ## Exact integral of the speed at regular times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}
variable {T R L : ℝ → ℝ → ℝ} {Z : ℝ → Slice P}

open Recovery Recovery.Evolution Recovery.Evolution.Sequence Recovery.Planar
variable {F H : ℕ → ℝ → ℝ → ℝ}

variable {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable (w : Motion a b β G D N Z X Y) (reg : Regular a b G D Z X Y)
  (chn : Change P c d a b G A J (gradient X) (gradient Y) (actualMass P X Y))
  (dx : ∀ t∈G,Differentiable ℝ (X t)) (j : ∀ t∈G,Differentiable ℝ (Y t))

theorem radius_mul (reg : 0≤x) (m n : ℝ) :
    radius (m*x) (n*x) = radius m n*x := by
  unfold radius
  rw [mul_pow,mul_pow,←add_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq reg]

include chn dx j in
theorem measured_on (i : t∈G) :
    measured (pull A X) (pull A Y) t = ∫ x in 0..P,speedAt X Y t x := by
  have o := chn.left.rad chn.right
  have l := chn.chart.change _ i
  change (∫ x in 0..1,radius (deriv (pull A X t) x) (deriv (pull A Y t) x))=
    ∫ x in 0..P,normAt (gradient X) (gradient Y) t x
  rw [←l.integral (o.cont _ i) (o.loop _ i)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(Chain chn.chart dx i x).deriv,(Chain chn.chart j i x).deriv]
  exact radius_mul (l.lower.le.trans (l.bound x)) _ _

include w reg chn dx j in
theorem components (m : ContinuousOn (actualMass P X Y) (Icc a b))
    (x : regular a b (pull A X)) (y : regular a b (pull A Y)) :
    Component a b G (pull A X) ∧ Component a b G (pull A Y) := by
  obtain ⟨v,q⟩ := w.strong reg
  have k := Strong.of_trace chn.period w.clock v
  have r := Strong.of_trace chn.period w.clock q
  exact ⟨component w.clock chn m k r dx chn.left k
    (fun _ i _ => (norm_left _ _).trans (chn.size _ i _)) x,
    component w.clock chn m k r j chn.right r
    (fun _ i _ => (norm_right _ _).trans (chn.size _ i _)) y⟩

end Pullback
end Phase

end

/-! ## Profiles and length equality throughout the time interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}
variable {T R L : ℝ → ℝ → ℝ} {Z : ℝ → Slice P}

open Recovery Recovery.Evolution Recovery.Evolution.Sequence Recovery.Planar
variable {F H : ℕ → ℝ → ℝ → ℝ}

variable {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable (w : Motion a b β G D N Z X Y) (reg : Regular a b G D Z X Y)
  (chn : Change P c d a b G A J (gradient X) (gradient Y) (actualMass P X Y))
  (dx : ∀ t∈G,Differentiable ℝ (X t)) (j : ∀ t∈G,Differentiable ℝ (Y t))

variable {k₀ k₁ H₀ : ℝ}
  (ann : Annulus G Z k₀ k₁) (ad₁ : Admissible G D Z 0 1) (ad₂ : Admissible G D Z 1 H₀)
  (cx : regular a b (pull A X)) (cy : regular a b (pull A Y))
  (ux : Uniform a b G F (pull A X)) (uy : Uniform a b G H (pull A Y))
include w reg chn dx j ann ad₁ ad₂ cx cy ux uy

theorem profiles :
    Profile a b F (pull A X) (gradient (pull A X)) ∧
    Profile a b H (pull A Y) (gradient (pull A Y)) ∧
    EqOn (fun t => measured (pull A X) (pull A Y) t/β)
      (actualLength P β X Y) (Icc a b) := by
  obtain ⟨_,r,s,_⟩ := w.physical reg ann ad₁ ad₂
  obtain ⟨p,q⟩ := components w reg chn dx j (r.1.continuousOn.mono Icc_subset_uIcc) cx cy
  refine ⟨p.profile w.clock ux,q.profile w.clock uy,?_⟩
  have k := (measured_continuous p.trace q.trace).div_const β
  have l := isClosed_Icc.isClosed_eq k (s.1.continuousOn.mono Icc_subset_uIcc)
  intro t i
  apply (closure_minimal _ l (w.clock.dense i)).2
  intro v g
  exact ⟨Ioo_subset_Icc_self (w.clock.good g),
    congrArg (· / β) (measured_on chn dx j g)⟩

variable {I₀ : Set ℝ} {ε : ℕ → ℝ} {E₁ D₁ L₁ : ℕ → ℝ → ℝ} {Q₁ : ℝ → ℝ}
  {F₁ H₁ J₁ J₂ : ℕ → ℝ → ℝ → ℝ}

theorem physical_length (i : Limit a b C ε E₁ D₁ Q₁ F F₁ J₁)
    (l : Limit a b C ε E₁ D₁ Q₁ H H₁ J₂)
    (v : IsCompact I₀) (n : I₀ ⊆ Ioo a b)
    (o : ∀ k,∀ t∈I₀,∃ z : Oscillation.Wave (L₁ k t) (ε k) C β (J₁ k t) (J₂ k t),
      (∫ x in 0..L₁ k t,z.F x^2)=D₁ k t) :
    TendstoUniformlyOn L₁ (actualLength P β X Y) atTop I₀ := by
  obtain ⟨f,g,s⟩ := profiles w reg chn dx j ann ad₁ ad₂ cx cy ux uy
  have pair := RecoveryLimit.Pair.mk i l f g
  exact (pair.original_length v n w.coeff o).congr_right (s.mono (n.trans Ioo_subset_Icc_self))

end Pullback
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Pullback.component
#print axioms LengthGrowth.LongChords.Phase.Pullback.Component.profile
#print axioms LengthGrowth.LongChords.Phase.Pullback.measured_continuous
#print axioms LengthGrowth.LongChords.Phase.Pullback.measured_on
#print axioms LengthGrowth.LongChords.Phase.Pullback.components
#print axioms LengthGrowth.LongChords.Phase.Pullback.profiles
#print axioms LengthGrowth.LongChords.Phase.Pullback.physical_length
