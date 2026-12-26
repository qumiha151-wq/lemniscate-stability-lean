import LengthGrowth.LongChords.FlowDissipation

/-! # Compactness and the time change by actual energy loss -/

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
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Compactness
variable {Y : Type} [MetricSpace Y] {K₀ : Set Y} {F : ℕ → Y → ℝ}

def Tight (K₀ : Set Y) (F : ℕ → Y → ℝ) :=
  ∀ e : ℝ,0<e → ∃ d : ℝ,0<d ∧ ∀ᶠ n in atTop,∀ x∈K₀,∀ y∈K₀,dist x y<d →
    dist (F n x) (F n y)<e

theorem sample (h : IsCompact K₀) (r : ∀ n,∀ x∈K₀,|F n x|≤C) :
    ∃ j : ℕ → ℕ,StrictMono j ∧
      ∀ d : ℝ,0<d → ∃ s : Set Y,s.Finite ∧ s ⊆ K₀ ∧
        K₀ ⊆ ⋃ x∈s,Metric.ball x d ∧ ∀ x∈s,CauchySeq (fun i => F (j i) x) := by
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp h
  obtain ⟨s,a,b⟩ := TopologicalSpace.exists_countable_dense K₀
  let : Countable s := a.to_subtype
  let x : s → Y := fun t => t.val.val
  have l (i) : x i∈K₀ := i.val.property
  have k := isCompact_pi_infinite (s:=fun _ : s => Icc (-C) C) (fun _ => isCompact_Icc)
  obtain ⟨p,_,j,z,v⟩ := k.tendsto_subseq (x:=fun n i => F n (x i))
    (fun n i => abs_le.mp (r n _ (l i)))
  refine ⟨j,z,fun d m => ?_⟩
  have c : K₀ ⊆ ⋃ i : s,Metric.ball (x i) d := by
    intro y e
    obtain ⟨u,n,t⟩ := b.exists_dist_lt ⟨y,e⟩ m
    exact mem_iUnion.mpr ⟨⟨u,n⟩,t⟩
  obtain ⟨t,w⟩ := h.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) c
  refine ⟨x '' (t : Set s),t.finite_toSet.image x,image_subset_iff.mpr (fun i _ => l i),?_,?_⟩
  · intro y e
    obtain ⟨i,q⟩ := mem_iUnion.mp (w e)
    exact mem_biUnion (mem_image_of_mem x (show i∈(t : Set s) from (mem_iUnion.mp q).choose))
      (mem_iUnion.mp q).choose_spec
  · rintro _ ⟨i,_,rfl⟩
    exact (tendsto_pi_nhds.mp v i).cauchySeq

end Compactness
end Material
end Recovery

end

/-! ## Compactness for a modulus with vanishing errors -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Compactness
variable {Y : Type} [MetricSpace Y] {K₀ : Set Y} {F : ℕ → Y → ℝ}

theorem subsequence (h : IsCompact K₀) (r : ∀ n,∀ x∈K₀,|F n x|≤C)
    (c : ∀ n,ContinuousOn (F n) K₀) (a : Tight K₀ F) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ f,ContinuousOn f K₀ ∧
      TendstoUniformlyOn (F ∘ j) f atTop K₀ := by
  obtain ⟨j,z,v⟩ := sample h r
  have k : UniformCauchySeqOn (F ∘ j) atTop K₀ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro e i
    have q : 0<e/3 := by positivity
    obtain ⟨d,m,l⟩ := a _ q
    obtain ⟨s,p,b,w,g⟩ := v _ m
    have u := z.tendsto_atTop.eventually l
    have y : ∀ᶠ N : ℕ in atTop,∀ x∈s,∀ n≥N,∀ k≥N,dist (F (j n) x) (F (j k) x)<e/3 := by
      apply (eventually_all_finite p).mpr
      intro x t
      obtain ⟨N,l⟩ := Metric.cauchySeq_iff.mp (g x t) _ q
      exact (eventually_ge_atTop N).mono fun _ o _ i _ r => l _ (o.trans i) _ (o.trans r)
    obtain ⟨N,l⟩ := eventually_atTop.1 (u.and y)
    refine ⟨N,fun n kn k kk x e₀ => ?_⟩
    obtain ⟨y,v,t⟩ := mem_iUnion₂.mp (w e₀)
    have s₁ := (l n kn).1 x e₀ y (b v) t
    have s₂ := (l k kk).1 x e₀ y (b v) t
    have s₃ := (l _ le_rfl).2 y v n kn k kk
    dsimp only [Function.comp_apply]
    linarith only [s₁,s₂,s₃,dist_triangle (F (j n) x) (F (j n) y) (F (j k) y),
      dist_triangle_right (F (j n) x) (F (j k) x) (F (j k) y)]
  choose! f i using fun x (v : x∈K₀) => cauchySeq_tendsto_of_complete (k.cauchySeq v)
  have r := k.tendstoUniformlyOn_of_tendsto i
  exact ⟨j,z,f,r.continuousOn (Eventually.of_forall (fun i => c (j i))).frequently,r⟩

end Compactness
end Material
end Recovery

end

/-! ## Uniform energy and total dissipation from the two geometric bounds -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

/-- K is the physical scale, M is the common upper bound in the two
rescaled hypotheses of the phase limit. -/
structure Flow (T K M : ℝ) where
  shape : ForwardImmersion
  flow : shape.IsNormalFEF
  duration : 0<T
  zoom : 0<K
  bd : 0<M
  length : ∀ t∈Icc 0 T,shape.length t≤M*K
  envelope : ∀ t∈Icc 0 T,cap shape t (M*K^2)
namespace Flow
variable (p : Flow T K M)

def energy := scaledE p.shape K
def loss := scaledD p.shape K
def size (t : ℝ) := p.shape.length t/K

theorem positive (t) : 0≤p.energy t := div_nonneg (p.shape.energy_nonneg t) (pow_nonneg p.zoom.le _)
theorem pos_loss (t) : 0≤p.loss t := div_nonneg (p.shape.dissipation_nonneg t) (pow_nonneg p.zoom.le _)

theorem bounded (i : t∈Icc 0 T) : p.energy t≤M^2 := by
  let r := p.shape.regularPositionAt i.1
  let x := p.shape.position t
  have q : 0≤M*K^2 := mul_nonneg p.bd.le (sq_nonneg K)
  have l : p.shape.energy t≤M*K^2*p.shape.length t := by
    change materialEnergy x p.shape.period≤M*K^2*materialLength x p.shape.period
    rw [materialEnergy,materialLength,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    have g : Continuous (ActualFlow.speed x) := (speed_smooth r.smooth r.regular).continuous
    have k : Continuous (curvature x) := (curvature_smooth r.smooth r.regular).continuous
    exact intervalIntegral.integral_mono_on p.shape.period_pos.le
      ((continuous_const.mul ((k.pow 2).mul g)).intervalIntegrable _ _)
      ((continuous_const.mul g).intervalIntegrable _ _) (fun u v => by
        have z := pow_le_pow_left₀ (abs_nonneg _) (sup_bound r.regular (p.envelope t i u v)).1 2
        rw [sq_abs,Real.sq_sqrt (mul_nonneg (by norm_num) q)] at z
        change curvature x u ^ 2 ≤ 2 * (M*K^2) at z
        change (1:ℝ)/2*(curvature x u^2*ActualFlow.speed x u)≤_
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [z]) (norm_nonneg _))
  exact (div_le_iff₀ (pow_pos p.zoom 3)).mpr
    ((l.trans (mul_le_mul_of_nonneg_left (p.length t i) q)).trans_eq (by ring))

theorem ordered : AntitoneOn p.energy (Ici 0) :=
  fun _ x _ y h => div_le_div_of_nonneg_right (p.shape.energy_antitoneOn p.flow x y h)
    (pow_nonneg p.zoom.le 3)

theorem ce : ContinuousOn p.energy (Ici 0) := p.shape.energy_continuousOn.div_const _
theorem cl : ContinuousOn p.loss (Ici 0) := p.shape.dissipation_continuousOn.div_const _

theorem total (i : t∈Icc 0 T) :
    p.energy t+(∫ x in 0..t,p.loss x)=p.energy 0 := by
  unfold loss energy scaledE scaledD
  rw [intervalIntegral.integral_div,←add_div,p.shape.energy_add_integral_dissipation p.flow le_rfl i.1]

end Flow

end Material
end Recovery

end

/-! ## The increasing change of time from physical energy loss -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
namespace Flow
variable (p : Flow T K M)

def span := T+p.energy 0-p.energy T
def time (t) := (t+p.energy 0-p.energy t)/p.span
def phys := Function.invFunOn p.time (Icc 0 T)
def clockEnergy (s) := p.energy (p.phys s)

theorem span_eq : p.span=T+(∫ x in 0..T,p.loss x) := by
  unfold span
  linarith only [p.total (right_mem_Icc.mpr p.duration.le)]

theorem span_low : T≤p.span := by
  unfold span
  linarith only [p.ordered (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr p.duration.le) p.duration.le]
theorem span_pos : 0<p.span := p.duration.trans_le p.span_low
theorem span_up : p.span≤T+M^2 := by
  unfold span
  linarith only [p.bounded (left_mem_Icc.mpr p.duration.le),p.positive T]
theorem t0 : p.time 0=0 := by simp [time]
theorem t1 : p.time T=1 := div_self p.span_pos.ne'
theorem ct : ContinuousOn p.time (Icc 0 T) :=
  ((continuousOn_id.add continuousOn_const).sub (p.ce.mono (fun _ i => i.1))).div_const _

theorem strict : StrictMonoOn p.time (Icc 0 T) := by
  intro x v y u r
  apply (div_lt_div_iff_of_pos_right p.span_pos).mpr
  linarith only [r,p.ordered v.1 u.1 r.le]

theorem range : MapsTo p.time (Icc 0 T) (Icc 0 1) := by
  intro x h
  exact ⟨p.t0.ge.trans (p.strict.monotoneOn (left_mem_Icc.mpr p.duration.le) h h.1),
    (p.strict.monotoneOn h (right_mem_Icc.mpr p.duration.le) h.2).trans p.t1.le⟩
theorem image (i : s∈Icc 0 1) : ∃ t∈Icc 0 T,p.time t=s :=
  intermediate_value_Icc p.duration.le p.ct (by rwa [p.t0,p.t1] : s∈Icc (p.time 0) (p.time T))

theorem within (i : s∈Icc 0 1) : p.phys s∈Icc 0 T := Function.invFunOn_mem (p.image i)
theorem right (i : s∈Icc 0 1) : p.time (p.phys s)=s := Function.invFunOn_eq (p.image i)
theorem left (i : t∈Icc 0 T) : p.phys (p.time t)=t := p.strict.injOn.leftInvOn_invFunOn i
theorem initial : p.phys 0=0 := by simpa only [p.t0] using p.left (left_mem_Icc.mpr p.duration.le)
theorem last : p.phys 1=T := by simpa only [p.t1] using p.left (right_mem_Icc.mpr p.duration.le)

theorem mono : StrictMonoOn p.phys (Icc 0 1) := by
  intro x i y j h
  exact (p.strict.lt_iff_lt (p.within i) (p.within j)).mp (by rwa [p.right i,p.right j])

theorem affine (i : t∈Icc 0 1) : p.clockEnergy t=p.energy 0+p.phys t-p.span*t := by
  have e := (div_eq_iff p.span_pos.ne').mp (p.right i)
  unfold clockEnergy
  linarith only [e]

end Flow
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Compactness.sample
#print axioms LengthGrowth.LongChords.Recovery.Material.Compactness.subsequence
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.bounded
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.total
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.span_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.right
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.left
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.mono
#print axioms LengthGrowth.LongChords.Recovery.Material.Flow.affine
