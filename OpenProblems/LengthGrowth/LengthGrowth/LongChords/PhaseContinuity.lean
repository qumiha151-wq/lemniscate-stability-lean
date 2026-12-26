import LengthGrowth.LongChords.PhaseModulus

/-! # L² continuity and identification of both integrals at every time -/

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
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

abbrev Space (P : ℝ) := Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) P))

def embed (P : ℝ) (f : ℝ → ℝ) : Space P := by
  classical
  exact if h : MemLp f 2 (volume.restrict (Ioc 0 P)) then h.toLp f else 0

theorem coe_embed (h : Sq P f) :
    ⇑(embed P f) =ᵐ[volume.restrict (Ioc 0 P)] f := by
  have m := (memLp_two_iff_integrable_sq h.1.1.aestronglyMeasurable).mpr h.2.1
  unfold embed
  rw [dif_pos m]
  exact m.coeFn_toLp

theorem metric_gap (p : 0<P) (i : Sq P f) (j : Sq P g) :
    dist (embed P f) (embed P g)^2=gap P f g := by
  unfold gap normSq
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq,L2.inner_def,
    intervalIntegral.integral_of_le p.le]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (embed P f) (embed P g),coe_embed i,coe_embed j] with s l h k
  simp only [l,Pi.sub_apply,h,k,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem integral_cont (j : x∈Icc 0 P) :
    Continuous (fun l : Space P => ∫ s in 0..x,l s) := by
  let μ := volume.restrict (Ioc (0:ℝ) P)
  let A := Ioc (0:ℝ) x
  have k : μ A≠⊤ := measure_ne_top _ _
  have h : (fun l : Space P => ∫ s in 0..x,l s)=
      fun l => inner ℝ (indicatorConstLp 2 measurableSet_Ioc k 1) l := by
    funext l
    rw [L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_le j.1]
    unfold μ
    rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right j.2)]
  rw [h]
  exact continuous_const.inner continuous_id

theorem identify (p : 0<P) (L : Space P)
    (e : ∀ x∈Icc 0 P, (∫ s in 0..x,L s)=f x-f 0) :
    ⇑L =ᵐ[volume.restrict (Ioc 0 P)] deriv f := by
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr
    ((Lp.memLp L).integrable (by norm_num))
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [k.ae_hasDerivAt_integral,Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=P)] with x d l i
  have j : x∈Ioo 0 P := Eq.mpr l i
  have q := (d (by rw [uIcc_of_le p.le]; exact Ioo_subset_Icc_self j) 0 left_mem_uIcc).add_const (f 0)
  have y : HasDerivAt f (L x) x := by
    apply q.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with s i
    rw [e s i,sub_add_cancel]
  exact y.deriv.symm

end Time
end Phase

end

/-! ## Identification by interval tests against the position trace -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}
variable (p : 0<P) (w : Clock a b G D N) (path₁ : Path P a b G N X V)
variable (u₁ : Spatial P G D X U)
include p w path₁ u₁

theorem Spatial.recover (t) (i : t∈G) (x) (j : x∈Icc 0 P) :
    (∫ s in 0..x,embed P (U t) s)=X t x-X t 0 := by
  have k : uIcc 0 x ⊆ uIcc 0 P := by
    rw [uIcc_of_le j.1,uIcc_of_le p.le]
    exact Icc_subset_Icc le_rfl j.2
  rw [←((path₁.spatial _ (Ioo_subset_Icc_self (w.good i))).mono k).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le j.1,intervalIntegral.integral_of_le j.1]
  apply integral_congr_ae
  apply Filter.Eventually.filter_mono (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right j.2) le_rfl))
  filter_upwards [coe_embed (Sq.of_cont (u₁.ac t i).continuousOn),
    ae_restrict_of_ae (u₁.derivative t i),ae_restrict_mem measurableSet_Ioc] with s h d a
  exact h.trans (d (by rwa [uIoc_of_le p.le])).symm

theorem Spatial.strong (c : ∀ x∈Icc 0 P,ContinuousOn (fun t => X t x) (Icc a b)) :
    ∃ L : ℝ → Space P,ContinuousOn L (Icc a b) ∧
      (∀ t∈Icc a b, ⇑(L t) =ᵐ[volume.restrict (Ioc 0 P)] deriv (X t)) ∧
      EqOn L (fun t => embed P (U t)) G := by
  obtain ⟨L,r,e,_⟩ := w.complete (fun t => embed P (U t)) (by
    intro s i t j
    rw [metric_gap p (.of_cont (u₁.ac s i).continuousOn) (.of_cont (u₁.ac t j).continuousOn)]
    exact u₁.modulus p w path₁ i j)
  refine ⟨L,r,?_,e⟩
  intro t i
  apply identify p
  intro x j
  have h := (integral_cont j).comp_continuousOn r
  have m := isClosed_Icc.isClosed_eq h ((c x j).sub (c 0 (left_mem_Icc.mpr p.le)))
  apply (closure_minimal _ m (w.dense i)).2
  intro s l
  refine ⟨Ioo_subset_Icc_self (w.good l),?_⟩
  simp only [Function.comp_apply,e l]
  exact u₁.recover p w path₁ s l x j

end Time
end Phase

end

/-! ## Spatial representatives of the two tangent components -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

def TX (Z : ℝ → Slice P) t := (Z t).tangent (Z t).x
def TY (Z : ℝ → Slice P) t := (Z t).tangent (Z t).y
def radius (x y : ℝ) := √(x^2+y^2)
def speedAt (X Y : ℝ → ℝ → ℝ) t s := radius (deriv (X t) s) (deriv (Y t) s)

theorem rad_tangent (z : Slice P) (s) :
    radius (z.tangent z.x s) (z.tangent z.y s)=1/z.u s^2 := by
  unfold radius Slice.tangent
  rw [div_pow,div_pow,←add_div,z.unit,←one_pow 2 (M:=ℝ),←div_pow,
    Real.sqrt_sq (by positivity),one_pow]

theorem tangent_ac (z : Slice P) (i : AC2 P f) :
    AbsolutelyContinuousOnInterval (z.tangent f) 0 P := by
  obtain ⟨s,_,j⟩ := isCompact_uIcc.exists_isMinOn (show (uIcc 0 P).Nonempty from
    ⟨0,left_mem_uIcc⟩) (z.au.cont.pow 2)
  have k := inverse_ac (ac_pow z.au.1 2) (sq_pos_of_pos (z.positive s)) (fun _ l => j l)
  unfold Slice.tangent
  simp only [div_eq_mul_inv]
  exact i.1.fun_mul k

def DerivativeTrace (P a b : ℝ) (G : Set ℝ) (X U : ℝ → ℝ → ℝ) : Prop :=
  ∃ L : ℝ → Space P,ContinuousOn L (Icc a b) ∧
    (∀ t∈Icc a b, ⇑(L t) =ᵐ[volume.restrict (Ioc 0 P)] deriv (X t)) ∧
    EqOn L (fun t => embed P (U t)) G

structure Regular (a b : ℝ) (G : Set ℝ) (D : ℝ → ℝ)
    (Z : ℝ → Slice P) (X Y : ℝ → ℝ → ℝ) : Prop where
  x : ∀ s∈Icc 0 P,ContinuousOn (fun t => X t s) (Icc a b)
  y : ∀ s∈Icc 0 P,ContinuousOn (fun t => Y t s) (Icc a b)
  dx : ∀ t∈G,Tested P (D t) (fun s => -2*TX Z t s)
  dy : ∀ t∈G,Tested P (D t) (fun s => -2*TY Z t s)

theorem Motion.strong (mtn : Motion a b β G D N Z X Y) (h : Regular a b G D Z X Y) :
    DerivativeTrace P a b G X (TX Z) ∧ DerivativeTrace P a b G Y (TY Z) := by
  have x : Spatial P G D X (TX Z) := by
    refine ⟨fun t _ => tangent_ac _ (Z t).ax,?_,h.dx,mtn.tx⟩
    intro t _
    simp only [TX,Slice.tangent,(Z t).loopX,(Z t).loopU]
  have y : Spatial P G D Y (TY Z) := by
    refine ⟨fun t _ => tangent_ac _ (Z t).ay,?_,h.dy,mtn.ty⟩
    intro t _
    simp only [TY,Slice.tangent,(Z t).loopY,(Z t).loopU]
  exact ⟨x.strong (Z 0).period mtn.clock mtn.first h.x,
    y.strong (Z 0).period mtn.clock mtn.second h.y⟩

end Time
end Phase

end

/-! ## Almost everywhere convergence along regular times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

theorem DerivativeTrace.extract (w : Clock a b G D N) (d : DerivativeTrace P a b G X U)
    (c : ∀ t,ContinuousOn (U t) (uIcc 0 P)) {s : ℕ → ℝ} (i : ∀ n,s n∈G)
    (j : t∈Icc a b) (k : Tendsto s atTop (𝓝 t)) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ᵐ x ∂volume.restrict (Ioc 0 P),
      Tendsto (fun n => U (s (σ n)) x) atTop (𝓝 (deriv (X t) x)) := by
  obtain ⟨L,l,e,h⟩ := d
  have v : Tendsto s atTop (𝓝[Icc a b] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall fun n => Ioo_subset_Icc_self (w.good (i n))⟩
  obtain ⟨σ,m,n⟩ := (tendstoInMeasure_of_tendsto_Lp ((l t j).tendsto.comp v)).exists_seq_tendsto_ae
  have g : ∀ᵐ x ∂volume.restrict (Ioc 0 P),∀ n,L (s n) x=U (s n) x := by
    apply ae_all_iff.mpr
    intro n
    rw [h (i n)]
    exact coe_embed (Sq.of_cont (c _))
  refine ⟨σ,m,?_⟩
  filter_upwards [g,n,e t j] with x r a b
  simpa only [Function.comp_apply,r,b] using a

theorem Motion.radial (mtn : Motion a b β G D N Z X Y) (h : Regular a b G D Z X Y)
    (j : t∈Icc a b) :
    ∃ s : ℕ → ℝ,(∀ n,s n∈G) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 P),
      Tendsto (fun n => 1/(Z (s n)).u x^2) atTop (𝓝 (speedAt X Y t x)) := by
  obtain ⟨d,e⟩ := mtn.strong h
  obtain ⟨s,i,k⟩ := mem_closure_iff_seq_limit.mp (mtn.clock.dense j)
  obtain ⟨σ,m,f⟩ := d.extract mtn.clock (fun s => (Z s).tangent_cont (Z s).ax) i j k
  obtain ⟨τ,n,g⟩ := e.extract mtn.clock (fun s => (Z s).tangent_cont (Z s).ay)
    (fun n => i (σ n)) j (k.comp m.tendsto_atTop)
  refine ⟨_,fun n => i (σ (τ n)),(k.comp m.tendsto_atTop).comp n.tendsto_atTop,?_⟩
  filter_upwards [f,g] with x f₁ g₁
  have y := (((f₁.comp n.tendsto_atTop).pow 2).add (g₁.pow 2)).sqrt
  simp only [Function.comp_apply] at y
  change Tendsto (fun m => radius (TX Z (s (σ (τ m))) x) (TY Z (s (σ (τ m))) x))
    atTop (𝓝 (speedAt X Y t x)) at y
  simpa only [TX,TY,rad_tangent] using y

end Time
end Phase

end

/-! ## Passing both integrals to every time in the compact interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

structure Annulus (G : Set ℝ) (Z : ℝ → Slice P) (c d : ℝ) : Prop where
  pos : 0<c
  bounds : ∀ t∈G,∀ x∈Icc 0 P,1/(Z t).u x^2∈Icc c d

def actualMass (P : ℝ) (X Y : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in 0..P,1/speedAt X Y t x

def actualLength (P β : ℝ) (X Y : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ x in 0..P,speedAt X Y t x)/β

theorem Motion.identify (mtn : Motion a b β G D N Z X Y) (h : Regular a b G D Z X Y)
    (k : Annulus G Z c d) (j : t∈Icc a b)
    (u : Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) f)
    (v : Trace a b G (fun t => (Z t).size/β) (fun t => 3*(Z t).expansion) g) :
    (∀ᵐ x ∂volume.restrict (Ioc 0 P),speedAt X Y t x∈Icc c d) ∧
      f t=actualMass P X Y t ∧ g t=actualLength P β X Y t := by
  obtain ⟨s,i,l,a₀⟩ := mtn.radial h j
  have p := (Z t).period
  have y : ∀ᵐ x ∂volume.restrict (Ioc 0 P),speedAt X Y t x∈Icc c d := by
    filter_upwards [a₀,ae_restrict_mem measurableSet_Ioc] with x q r
    exact isClosed_Icc.mem_of_tendsto q (Eventually.of_forall fun n =>
      k.bounds _ (i n) _ (Ioc_subset_Icc_self r))
  have e : Tendsto s atTop (𝓝[uIcc a b] t) := by
    rw [uIcc_of_le mtn.clock.span.le]
    exact tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall fun n =>
      Ioo_subset_Icc_self (mtn.clock.good (i n))⟩
  have r : t∈uIcc a b := by rwa [uIcc_of_le mtn.clock.span.le]
  have m (n) : ContinuousOn (fun x => (Z (s n)).u x^2) (Ioc 0 P) :=
    ((Z (s n)).au.cont.pow 2).mono (by rw [uIcc_of_le p.le];exact Ioc_subset_Icc_self)
  refine ⟨y,?_,?_⟩
  · have a₁ : ∀ᵐ x ∂volume.restrict (Ioc 0 P),
        Tendsto (fun n => (Z (s n)).u x^2) atTop (𝓝 (1/speedAt X Y t x)) := by
      filter_upwards [a₀,y] with x q z
      simpa only [one_div,inv_inv] using q.inv₀ (k.pos.trans_le z.1).ne'
    have o := tendsto_integral_of_dominated_convergence (fun _ => 1/c)
      (fun n => (m n).aestronglyMeasurable measurableSet_Ioc)
      (integrable_const _) (by
        intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x q
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have l := (k.bounds _ (i n) _ (Ioc_subset_Icc_self q)).1
        exact (le_div_iff₀ k.pos).mpr (by
          rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos ((Z (s n)).positive x))).mp l)) a₁
    unfold actualMass
    rw [intervalIntegral.integral_of_le p.le]
    apply tendsto_nhds_unique_of_eventuallyEq ((u.1.continuousOn t r).tendsto.comp e) o
    filter_upwards with n
    simp only [Function.comp_apply,u.2.1 (i n),Slice.mass,intervalIntegral.integral_of_le p.le]
  · have o := tendsto_integral_of_dominated_convergence (fun _ => d)
      (fun n => (continuousOn_const.div (m n)
        (fun x _ => (sq_pos_of_pos ((Z (s n)).positive x)).ne')).aestronglyMeasurable measurableSet_Ioc)
      (integrable_const _) (by
        intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x q
        simp only [Pi.div_apply,Real.norm_eq_abs,abs_of_pos
          (div_pos zero_lt_one (sq_pos_of_pos ((Z (s n)).positive x)))]
        exact (k.bounds _ (i n) _ (Ioc_subset_Icc_self q)).2) a₀
    unfold actualLength
    rw [intervalIntegral.integral_of_le p.le]
    apply tendsto_nhds_unique_of_eventuallyEq ((v.1.continuousOn t r).tendsto.comp e)
      (o.div_const β)
    filter_upwards with n
    simp only [Function.comp_apply,v.2.1 (i n),Pi.div_apply,Slice.size,intervalIntegral.integral_of_le p.le]

end Time
end Phase

end

/-! ## Balance laws for the actual position trace -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

theorem Trace.replace {l a₀ : ℝ → ℝ} (w : Clock a b G D N)
    (u : Trace a b G f g l) (v : EqOn l a₀ (Icc a b)) : Trace a b G f g a₀ := by
  refine ⟨?_,(v.mono (w.good.trans Ioo_subset_Icc_self)).symm.trans u.2.1,?_⟩
  · apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
    intro ε e
    obtain ⟨δ,k,m⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp u.1 ε e
    refine ⟨δ,k,fun E i j => ?_⟩
    apply lt_of_eq_of_lt _ (m E i j)
    apply Finset.sum_congr rfl
    intro n h
    obtain ⟨x,y⟩ := i.1 n h
    rw [uIcc_of_le w.span.le] at x y
    rw [v x,v y]
  filter_upwards [u.2.2] with t h j
  apply (h j).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds j.1 j.2] with s k
  exact (v k).symm

theorem Motion.physical (mtn : Motion a b β G D N Z X Y)
    (h : Regular a b G D Z X Y) (k : Annulus G Z c d)
    (i : Admissible G D Z 0 1) (j : Admissible G D Z 1 K) :
    (∀ t∈Icc a b,∀ᵐ x ∂volume.restrict (Ioc 0 P),speedAt X Y t x∈Icc c d) ∧
    Trace a b G (fun t => (Z t).mass) (fun t => -3*β*(Z t).diss) (actualMass P X Y) ∧
    Trace a b G (fun t => (Z t).size/β) (fun t => 3*(Z t).expansion) (actualLength P β X Y) ∧
    StrictAntiOn (actualMass P X Y) (Icc a b) ∧
    StrictMonoOn (actualLength P β X Y) (Icc a b) ∧
    Energy P β a b (actualMass P X Y) := by
  obtain ⟨m,l,_,n,r,u,v⟩ := mtn.balance i j
  have g (t) (z : t∈Icc a b) := mtn.identify h k z u v
  have e : EqOn m (actualMass P X Y) (Icc a b) := fun _ z => (g _ z).2.1
  have a : EqOn l (actualLength P β X Y) (Icc a b) := fun _ z => (g _ z).2.2
  have p := u.replace mtn.clock e
  exact ⟨fun t z => (g t z).1,p,v.replace mtn.clock a,n.congr e,r.congr a,
    ⟨Z,G,D,N,mtn.clock,p⟩⟩

end Time
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Time.metric_gap
#print axioms LengthGrowth.LongChords.Phase.Time.identify
#print axioms LengthGrowth.LongChords.Phase.Time.Spatial.strong
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.strong
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.radial
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.identify
#print axioms LengthGrowth.LongChords.Phase.Time.Trace.replace
#print axioms LengthGrowth.LongChords.Phase.Time.Motion.physical
