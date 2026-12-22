import Migration.Carrier.NormalFlow.Characteristics
import Migration.Carrier.FreeFromSlices
import Migration.RestartMaterialNormal

/-! # From a strict passage to a smooth pure normal evolution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace NormalFlow

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}

def hold (p : a ≤ b) (X : ℝ → ℝ → ℂ) (s : ℝ) := X (projIcc a b p s)

theorem hold_eq (p : a ≤ b) (h : t ∈ Icc a b) : hold p X t = X t := by
  rw [hold,projIcc_of_mem p h]

theorem track (d : Immersion a b X) (p : a ≤ b) :
    Gap.RegularTrack (hold p X) := by
  have c : Continuous (fun y : ℝ × ℝ => (projIcc a b p y.1,y.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  exact ⟨⟨fun _ => d.closed _ (projIcc _ _ p _).property,
    fun _ => (d.space (projIcc _ _ p _).property).of_le (by decide),
    (slab_equiv.mpr d.spatial).cont.comp c,(slope_cont d).comp c⟩,
    fun _ => d.speed _ (projIcc _ _ p _).property,(second_cont d).comp c⟩

/-- Move the two observations to the interior while retaining the line,
the strict margin and arbitrarily accurate initial length and energy. -/
theorem inside_window (d : Immersion a b X) (h : a < b)
    (w : Gap.Window ν m B δ (X a) (X b)) (u : 0 < ε) :
    ∃ s t, a < s ∧ s < t ∧ t < b ∧ s-a < ε ∧ b-t < ε ∧
      Gap.Window ν m B δ (X s) (X t) ∧
      |Repeat.length (X s)-Repeat.length (X a)| < ε ∧
      |Repeat.energy (X s)-Repeat.energy (X a)| < ε := by
  have c := track d h.le
  have y : Gap.Window ν m B δ (hold h.le X a) (hold h.le X b) := by
    rw [hold_eq _ (left_mem_Icc.mpr h.le),hold_eq _ (right_mem_Icc.mpr h.le)]
    exact w
  have j := (y.restart c u).filter_mono (nhdsWithin_le_nhds (s:=Ioi a))
  have i : ∀ᶠ s in 𝓝[>] a, s < b ∧ s < a+ε :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h))
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_of_pos_right a u)))
  obtain ⟨s,as₀,⟨sb,sε⟩,q,l,k⟩ :=
    ((show ∀ᶠ s in 𝓝[>] a, s ∈ Ioi a from self_mem_nhdsWithin).and (i.and j)).exists
  have r := (q.open_end c.cont).filter_mono (nhdsWithin_le_nhds (s:=Iio b))
  have z : ∀ᶠ t in 𝓝[<] b, s < t ∧ b-ε < t :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds sb))
      (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_lt_self b u)))
  obtain ⟨t,tb,⟨st,tε⟩,f⟩ :=
    ((show ∀ᶠ t in 𝓝[<] b, t ∈ Iio b from self_mem_nhdsWithin).and (z.and r)).exists
  change a < s at as₀
  change t < b at tb
  have e := hold_eq (X:=X) h.le (show s ∈ Icc a b from ⟨as₀.le,sb.le⟩)
  rw [e,hold_eq _ (show t ∈ Icc a b from ⟨(as₀.trans st).le,tb.le⟩)] at f
  rw [e,hold_eq _ (left_mem_Icc.mpr h.le)] at l k
  exact ⟨s,t,as₀,st,tb,by linarith,by linarith,f,l,k⟩

end

/-! ## A smooth scalar field cancelling the tangential velocity -/

section
open Smoothing ArcGauge Evolution
variable {a b t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}

/-- The label speed needed to remove the entire tangential part. -/
def driftRate (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  -((tangentFlux κ γ x - fluxMean κ γ) * (Flow.speed γ x)⁻¹)

theorem rate_inside (d : EqualFlow a b κ X) (h : t ∈ Ioo a b) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => driftRate κ (X t))) (t,x) := by
  apply Rows.finish _ h
  intro j
  have r := joint_rows d j
  have i := (speed_rows d.toImmersion r).inv fun _ v y =>
    norm_ne_zero_iff.mpr (d.speed _ (Ioo_subset_Icc_self v) y)
  exact (((flux_rows d.toImmersion r κ).sub (mean_rows d r)).mul i).map
    Neg.neg (fun _ _ _ => contDiffAt_id.neg)

theorem rate_cycle (d : EqualFlow a b κ X) (h : t ∈ Icc a b) :
    Function.Periodic (driftRate κ (X t)) (2*π) := by
  intro x
  rw [driftRate,flux_cycle d.toImmersion h,speed_cycle (d.closed _ h)]
  rfl

theorem remove_slide (n : deriv γ x ≠ 0) (κ : ℝ) :
    balancedVelocity κ γ x + driftRate κ γ x • deriv γ x =
      normalSpeed κ γ x • Flow.normal γ x := by
  have r : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr n
  rw [tangent_scale n,balancedVelocity,driftRate,smul_smul,neg_mul,mul_assoc,
    inv_mul_cancel₀ r,mul_one,neg_smul,add_neg_cancel_right]

theorem choose_clock (p : a < s) (q : s < t) (k : t < b) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ r, σ r ∈ Ioo a b) ∧
      ∀ r ∈ Icc 0 (t-s), σ r = s+r := by
  let ε := min (s-a) (b-t)/2
  have e : 0 < ε := half_pos (lt_min (sub_pos.mpr p) (sub_pos.mpr k))
  have v : a < s-ε := by unfold ε; linarith [min_le_left (s-a) (b-t)]
  have w : t+ε < b := by unfold ε; linarith [min_le_right (s-a) (b-t)]
  refine ⟨fun r => PhaseLinear.restrictTime s t ε (s+r),
    (PhaseLinear.restrict_smooth _ _ _).comp (contDiff_const.add contDiff_id),?_,?_⟩
  · intro r
    have l := PhaseLinear.restrict_mem e q.le (s+r)
    exact ⟨v.trans_le l.1,l.2.trans_lt w⟩
  intro r h
  exact PhaseLinear.restrict_eq e ⟨le_add_of_nonneg_right h.1,by linarith [h.2]⟩

variable {σ : ℝ → ℝ} (d : EqualFlow a b κ X) (c : ContDiff ℝ ∞ σ)
  (p : ∀ t, σ t ∈ Ioo a b)

def curve (d : EqualFlow a b κ X) (c : ContDiff ℝ ∞ σ)
    (p : ∀ t, σ t ∈ Ioo a b) : Flow.SmoothPeriodicImmersion univ where
  time_open := isOpen_univ
  period := 2*π
  period_pos := cycle_pos
  position t := X (σ t)
  periodic t _ := d.closed _ (Ioo_subset_Icc_self (p t))
  immersion t _ := d.speed _ (Ioo_subset_Icc_self (p t))
  joint_smooth := (smooth_on d).comp
    (((c.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun z _ => ⟨p z.1,mem_univ _⟩)

include d c p

theorem along_clock : ContDiff ℝ ∞ (Function.uncurry (fun t => driftRate κ (X (σ t)))) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (rate_inside d (p z.1) z.2).comp (f:=fun y : ℝ × ℝ => (σ y.1,y.2))
    z (((c.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

theorem curve_speed (e : ∀ r ∈ Icc 0 T, σ r = s+r)
    (h : t ∈ Ioo 0 T) (x : ℝ) :
    (curve d c p).velocity t x = balancedVelocity κ (X (σ t)) x := by
  have u : HasDerivAt σ 1 t :=
    ((hasDerivAt_id' t).const_add s).congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhds h.1 h.2] with y k using e y k)
  have v := (d.full (p t) x).scomp t u
  rw [one_smul] at v
  exact v.deriv

end

/-! ## Pure normal evolution with the same initial parametrization and all later images -/

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}

variable {σ : ℝ → ℝ} (d : EqualFlow a b κ X) (k : ContDiff ℝ ∞ σ)
  (p : ∀ t, σ t ∈ Ioo a b)

def labels (k₀ : ContDiff ℝ ∞ (Function.uncurry q)) (f : ∀ t x, 0 < deriv (q t) x)
    (g : ∀ t x, q t (x+2*π) = q t x + 2*π) : LabelMap (curve d k p) where
  period := 2*π
  period_pos := cycle_pos
  q := q
  smooth := k₀.contDiffOn
  degreeOne t _ := g t
  positive t _ := f t

theorem normal_path (Q : LabelMap (curve d k p)) (e : ∀ r ∈ Icc 0 T, σ r = s+r)
    (u : PathsOf (fun t => driftRate κ (X (σ t))) Q.q)
    (h : t ∈ Ioo 0 T) (x : ℝ) :
    Q.reparam.velocity t x =
      normalSpeed κ (Q.reparam.position t) x • Flow.normal (Q.reparam.position t) x := by
  have m := mem_univ t
  rw [Q.velocity_eq m,curve_speed d k p e h,(u.rate t x).deriv,
    normalSpeed,Q.curvature_eq m,Q.force_eq m,Flow.normal,Q.tangent_eq m]
  exact remove_slide (d.speed _ (Ioo_subset_Icc_self (p t)) (Q.q t x)) κ

include d k p in
theorem make_normal (e : ∀ r ∈ Icc 0 T, σ r = s+r) (v : 0 < T) :
    ∃ F, Gap.Evolution (normalSpeed κ) T F ∧ F 0 = X s ∧
      ∀ r ∈ Icc 0 T, Set.range (F r) = Set.range (X (s+r)) := by
  obtain ⟨q,u,h,f,g,o⟩ := smooth_characteristics (along_clock d k p)
    (fun t => rate_cycle d (Ioo_subset_Icc_self (p t)))
  let Q := labels d k p h f g
  refine ⟨Q.reparam.position,⟨v,?_,?_,?_,?_⟩,?_,?_⟩
  · exact Q.reparam.joint_smooth.mono (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
  · exact fun t _ => Q.reparam.periodic _ (mem_univ t)
  · exact fun t _ => Q.reparam.immersion _ (mem_univ t)
  · intro t w x
    exact (Flow.joint_smooth_time_hasDerivAt (f:=Q.reparam.position) isOpen_univ
      Q.reparam.joint_smooth (mem_univ t) x).congr_deriv (normal_path d k p Q e u w x)
  · funext x
    change X (σ 0) (q 0 x) = X s x
    rw [u.start,e 0 (left_mem_Icc.mpr v.le),add_zero]
  intro r w
  rw [← e r w]
  exact (o r).range_comp (X (σ r))

theorem pure_interval (d : EqualFlow a b κ X) (u : a < s) (w : s < t) (h : t < b) :
    ∃ F, Gap.Evolution (normalSpeed κ) (t-s) F ∧ F 0 = X s ∧
      ∀ r ∈ Icc 0 (t-s), Set.range (F r) = Set.range (X (s+r)) := by
  obtain ⟨σ,k,p,e⟩ := choose_clock u w h
  exact make_normal d k p e (sub_pos.mpr w)

end

/-! ## Retaining the gap in a smooth physical evolution -/

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}

theorem bottom_image (p : Function.Periodic γ (2*π))
    (q : Function.Periodic η (2*π)) (k : Set.range γ = Set.range η) (ν : ℂ) :
    Gap.bottom ν γ = Gap.bottom ν η := by
  have m (X : ℝ → ℂ) (c : Function.Periodic X (2*π)) :
      X '' cell = Set.range X := by simpa only [cell,zero_add] using c.image_Icc cycle_pos 0
  rw [Gap.bottom,Gap.bottom,Set.image_comp,Set.image_comp,m γ p,m η q,k]

theorem normal_window (d : EqualFlow a b κ X) (u : a < s) (w : s < t) (h : t < b)
    (e : Gap.Window ν m B δ (X s) (X t)) :
    ∃ F, Gap.Evolution (normalSpeed κ) (t-s) F ∧ F 0 = X s ∧
      Gap.Window ν m B δ (F 0) (F (t-s)) := by
  obtain ⟨F,f,g,q⟩ := pure_interval d u w h
  have p := right_mem_Icc.mpr (sub_pos.mpr w).le
  have y := q _ p
  rw [add_sub_cancel] at y
  have c : Continuous (F (t-s)) := (Gap.trace f.smooth p).continuous
  refine ⟨F,f,g,?_⟩
  rw [g]
  refine ⟨e.unit,e.init,c,e.low,?_⟩
  rw [bottom_image (f.per _ p) (d.closed _ ⟨(u.trans w).le,h.le⟩) y]
  exact e.high

theorem smooth_transfer (d : Transfer ν B a b κ X) (p : 0 < ε) :
    ∃ T F m δ, 0 < δ ∧ Gap.Evolution (normalSpeed κ) T F ∧
      Gap.Window ν m B δ (F 0) (F T) ∧
      |Repeat.length (F 0) - Repeat.length (X a)| < ε ∧
      |Repeat.energy (F 0) - Repeat.energy (X a)| < ε ∧
      |T - (b-a)| < 2*ε := by
  obtain ⟨m,δ,j,w⟩ := d.margin
  obtain ⟨s,t,u,v,h,k,l,g,f,z⟩ := inside_window d.flow.toImmersion d.order w p
  obtain ⟨F,c,y,o⟩ := normal_window d.flow u v h g
  exact ⟨t-s,F,m,δ,j,c,o,by rw [y]; exact f,by rw [y]; exact z,
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem free_normal : normalSpeed 0 = Gap.freeSpeed := by
  funext γ x
  simp only [normalSpeed,Gap.freeSpeed,zero_mul,zero_sub]

/-- Transfer an actual passage to a pure normal flow. This theorem no longer
mentions any estimates on a gauge or solver. -/
theorem normal_passage (d : Passage ν B a c b X) (p : 0 < ε) :
    ∃ T F m δ, 0 < δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window ν m B δ (F 0) (F T) ∧
      |Repeat.length (F 0) - Repeat.length (X a)| < ε ∧ |T - (b-a)| < 2*ε := by
  obtain ⟨Y,_,k,_,r⟩ := free_transfer d
  obtain ⟨T,F,m,δ,j,h,q,f,_,z⟩ := smooth_transfer r p
  rw [free_normal] at h
  rw [k] at f
  exact ⟨T,F,m,δ,j,h,q,f,z⟩

end

end NormalFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.NormalFlow.inside_window
#print axioms MigrationGeometry.Carrier.NormalFlow.rate_inside
#print axioms MigrationGeometry.Carrier.NormalFlow.remove_slide
#print axioms MigrationGeometry.Carrier.NormalFlow.curve_speed
#print axioms MigrationGeometry.Carrier.NormalFlow.normal_path
#print axioms MigrationGeometry.Carrier.NormalFlow.pure_interval
#print axioms MigrationGeometry.Carrier.NormalFlow.smooth_transfer
#print axioms MigrationGeometry.Carrier.NormalFlow.normal_passage
