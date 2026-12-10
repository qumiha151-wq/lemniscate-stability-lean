import LengthGrowth.ActualFlow.RadialSlabJetTrace
import LengthGrowth.ActualFlow.RadialInitialChart
import LengthGrowth.ActualFlow.RadialClockInverse
import LengthGrowth.ActualFlow.RadialFirstLoss

noncomputable section
open Set
open scoped ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

def normalizeRadius (r:ℝ→ℝ→ℝ) (R m:ℝ) (s x:ℝ):ℝ :=
  -1+r (fromAge R s) (m*x)/scaleAtAge R s

theorem normalize_third (r:ℝ→ℝ→ℝ) (R m s x:ℝ)
    (sr:ContDiff ℝ ∞ (r (fromAge R s))) :
    iteratedDeriv 3 (normalizeRadius r R m s) x =
      m^3*iteratedDeriv 3 (r (fromAge R s)) (m*x)/scaleAtAge R s := by
  unfold normalizeRadius
  rw [iteratedDeriv_const_add (by decide : 0<3),iteratedDeriv_div_const,
    iteratedDeriv_comp_const_mul (contDiff_infty.mp sr 3) m]

theorem normalized_chart_of_atlas {D:ForwardImmersion} {R m S t:ℝ} {h:ℝ→ℝ}
    (H:InitialPolar D R m h) (pt:0<t) (st:t<S)
    (good:∀w∈Icc 0 S,transverseAt D w) (C:ClosedPolarSlab D S (period*m) id) :
    ∃B:FiniteMaterialChart D m (referenceRadius R) (age R) h t,B.h=normalizeRadius C.interior.radius R m := by
  have zm:=H.multiplicity_pos
  have rr:=H.scale_pos
  have zs:=pt.trans st
  let r:=C.interior.radius
  let f:=normalizeRadius r R m
  let J:=Ioo 0 (age R S)
  have cp:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>(fromAge R z.1,m*z.2)) :=
    ((fromAge_smooth R).comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have memb s (hs:s∈J):fromAge R s∈Ioo 0 S := ⟨fromAge_pos rr hs.1,
    (fromAge_strict rr hs.2).trans_le (fromAge_age rr zs.le).le⟩
  have maps:MapsTo (fun z:ℝ×ℝ=>(fromAge R z.1,m*z.2)) (cylinder J) (cylinder (Ioo 0 S)) :=
    fun _ hz=>⟨memb _ hz.1,mem_univ _⟩
  have denom:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>scaleAtAge R z.1):=(scaleAtAge_smooth R).comp contDiff_fst
  have sf:ContDiffOn ℝ ∞ (Function.uncurry f) (cylinder J) :=
    contDiffOn_const.add ((C.interior.smooth_radius.comp cp.contDiffOn maps).div denom.contDiffOn
      (fun _ _=>(scaleAtAge_pos rr _).ne'))
  have ats:age R t<age R S:=(age_lt_age rr pt.le zs.le).mpr st
  have lower (s:ℝ) (hs:s∈Icc 0 (age R t)): fromAge R s∈Icc 0 S := by
    refine ⟨?_,((fromAge_strict rr).monotone hs.2).trans ?_⟩
    · simpa only [fromAge_zero] using (fromAge_strict rr).monotone hs.1
    · rw [fromAge_age rr pt.le];exact st.le
  have maps0 : MapsTo (fun z:ℝ×ℝ=>(fromAge R z.1,m*z.2)) (cylinder (Icc 0 (age R t))) (cylinder (Icc 0 S)) :=
    fun _ z=>⟨lower _ z.1,mem_univ _⟩
  have nz w (hw:w∈Icc 0 S) u := norm_pos_iff.mp (good w hw u).1
  have trace:=closed_radial_trace D C nz
  have radSmooth w (hw:w∈Icc 0 S) : ContDiff ℝ ∞ (r w) := by
    have sx:ContDiff ℝ ∞ (fun y=>D.position w (C.interior.inverse w y)):=
      (D.position_slice_smooth hw.1).comp (C.slice_inverse w hw)
    rw [show r w=(fun y=>‖D.position w (C.interior.inverse w y)‖) from funext (C.radial w hw)]
    exact sx.norm ℝ (fun y=>nz w hw _)
  have j3:ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv 3 (f z.1) z.2) (cylinder (Icc 0 (age R t))) := by
    apply ((continuousOn_const.mul ((regularJets.top r 3 trace).comp cp.continuous.continuousOn maps0)).div
      denom.continuous.continuousOn (fun _ _=>(scaleAtAge_pos rr _).ne')).congr
    intro z hz
    exact normalize_third r R m z.1 z.2 (radSmooth _ (lower _ hz.1))
  have ini:f 0=h := by
    funext x
    have z:(0:ℝ)∈Icc 0 S:=⟨le_rfl,zs.le⟩
    have g0:C.interior.inverse 0 (m*x)=m*x := by simpa only [C.start,id_eq] using C.right 0 z (m*x)
    have rp:=positive_radius_of_moment zm h H.smooth H.periodic H.small.le x
    change -1+C.interior.radius (fromAge R 0) (m*x)/scaleAtAge R 0=h x
    rw [fromAge_zero,scaleAtAge_zero,C.radial _ z,g0,H.initial]
    change -1+‖R • (((1+h (m*x/m):ℝ):ℂ)*axis (m*x))‖/R=h x
    rw [mul_div_cancel_left₀ x zm.ne',norm_smul,norm_mul,axis_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos rr,abs_of_pos rp]
    field_simp [rr.ne']
    ring
  refine ⟨⟨Ioo 0 S,isOpen_Ioo,(fun _ hw=>hw.1),⟨pt,st⟩,C.interior,J,isOpen_Ioo,
    age_pos rr pt,(fun _ hw=>⟨hw.1,hw.2.trans_lt ats⟩),
    (fun s hs=>⟨fromAge R s,memb _ ⟨hs.1,hs.2.trans ats⟩,age_fromAge rr s⟩),
    f,sf,?_,?_,ini ▸ H.smooth,ini ▸ H.periodic,?_,j3,ini,?_⟩,rfl⟩
  · intro s hs x
    change -1+C.interior.radius (fromAge R s) (m*(x+period))/scaleAtAge R s=_
    rw [show m*(x+period)=m*x+period*m by ring,C.interior.radius_periodic _ (memb _ hs)]
    rfl
  · intro s hs x
    change 0<1+(-1+r (fromAge R s) (m*x)/scaleAtAge R s)
    linarith only [div_pos (C.interior.radius_positive _ (memb _ hs) (m*x)) (scaleAtAge_pos rr s)]
  · exact continuousOn_const.add ((trace.continuous.comp cp.continuous.continuousOn maps0).div
      denom.continuous.continuousOn (fun _ _=>(scaleAtAge_pos rr _).ne'))
  · intro w hw y
    change r w y=referenceRadius R w*(1+(-1+r (fromAge R (age R w)) (m*(y/m))/scaleAtAge R (age R w)))
    rw [fromAge_age rr hw.1.le,show m*(y/m)=y by field_simp [zm.ne']]
    change _=referenceRadius R w*(1+(-1+r w y/referenceRadius R w))
    field_simp [(reference_pos rr w).ne']
    ring

theorem normalized_finite_chart {D:ForwardImmersion} {R m S t:ℝ} {h:ℝ→ℝ}
    (H:InitialPolar D R m h) (pt:0<t) (st:t<S)
    (good:∀w∈Icc 0 S,transverseAt D w) :
    Nonempty (FiniteMaterialChart D m (referenceRadius R) (age R) h t) := by
  obtain ⟨C⟩:=material_slab_atlas D (pt.trans st).le (mul_pos period_pos H.multiplicity_pos) id contDiff_id H.lift
    (fun _=>by simp only [id_eq,H.period_eq]) good
  obtain ⟨B,_⟩:=normalized_chart_of_atlas H pt st good C
  exact ⟨B⟩

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.normalized_finite_chart
