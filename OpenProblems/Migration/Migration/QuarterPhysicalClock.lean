import Migration.AngularLocalFlow

/-! Physical reconstruction retains the entire prescribed native interval
and the spatial derivative in the same arclength labels. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open AngularReality PhysicalModes GeometricRate Flow OneSided
set_option maxHeartbeats 1200000

theorem slab_from_native {γ : ℝ → ℂ} (perγ : Function.Periodic γ PhysicalModes.period)
    {h : ℝ} (hh : 0<h) {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (rc : Continuous r) (pr : ∀ t, 0 < r t) (S : SmoothNative 0 h r θ)
    (base : Continuous (fun t => (r t:ℂ)*velocity (θ t) 0))
    (vel : ∀ x, HasDerivAt γ (density r θ 0 x) x) :
    let H := ∫ t in 0..h, (r t)^4
    ∃ (clock : ℝ → ℝ) (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ),
      ElasticSlab γ H X A ∧ Continuous clock ∧ clock 0 = 0 ∧ clock H = h ∧
      ∀ t ∈ Icc 0 H, clock t ∈ Icc 0 h ∧ (∫ s in 0..clock t, (r s)^4) = t ∧
        ∀ x, HasDerivAt (X t) (density r θ (clock t) x) x := by
  have c : Continuous (density r θ 0) := S.densityContinuous.comp_continuous
    ((continuous_const (y:=(0:ℝ))).prodMk continuous_id) (fun x => ⟨⟨le_rfl,hh.le⟩,mem_univ x⟩)
  have close : (∫ s in 0..PhysicalModes.period, density r θ 0 s)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => vel s) (c.intervalIntegrable ..)]
    have edge := perγ 0
    rw [zero_add] at edge
    rw [edge,sub_self]
  let b := movingBase (γ 0) 0 r θ
  let Y := positionFromPhase b r θ
  have db (t : ℝ) : HasDerivAt b ((r t:ℂ)*velocity (θ t) 0) t :=
    (base.integral_hasStrictDerivAt (a:=0) (b:=t)).hasDerivAt.const_add (γ 0)
  have cb : Continuous b := continuous_iff_continuousAt.mpr (fun t => (db t).continuousAt)
  have cD : Continuous (fun z : Icc 0 h × ℝ => density r θ z.1.val z.2) :=
    S.densityContinuous.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,mem_univ _⟩)
  have cInt := intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
    (f:=fun t : Icc 0 h => density r θ t.val) cD
  have cY : Continuous (fun z : Icc 0 h × ℝ => Y z.1.val z.2) :=
    (cb.comp (continuous_subtype_val.comp continuous_fst)).add cInt
  have y0 : Y 0 0=γ 0 := by simp [Y,b,positionFromPhase,movingBase]
  have spatial := fun t (ht : t∈Icc 0 h) => reconstruct_closed S b close ht (pr t)
  have move := fun t (ht : t∈Ioo 0 h) s => reconstructed_normal_law S b ht (pr t) (db t) s
  have initY : Y 0=γ := by
    have d (s : ℝ) : HasDerivAt (Y 0-γ) 0 s := by
      have e := ((spatial 0 ⟨le_rfl,hh.le⟩).2 s).1
      simpa only [sub_self] using e.sub (vel s)
    funext s
    have cons := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) s 0
    simpa only [Pi.sub_apply,y0,sub_self,sub_eq_zero] using cons
  let q := fun t => (r t)⁻¹
  have qc : Continuous q := rc.inv₀ (fun t => (pr t).ne')
  obtain ⟨p,clock,cc,cs,ce,inv,rate⟩ := Clock.exists_inverse q qc (fun t => inv_pos.mpr (pr t)) hh
  let H := Clock.elapsed q 0 h

  have elapsed (x : ℝ) : Clock.elapsed q 0 x = ∫ t in 0..x, (r t)^4 := by
    simp [Clock.elapsed,q]
  dsimp only
  rw [←elapsed h]
  refine ⟨clock,fun t => Y (clock t),fun t s => tangentRate (θ (clock t)) s/(r (clock t))^3,
    ⟨p,?_,?_,?_,?_⟩,cc,cs,ce,?_⟩
  · exact (congrArg Y cs).trans initY
  · have cq : Continuous (fun z : Icc 0 H × ℝ => (⟨clock z.1.val,(inv _ z.1.property).1⟩ : Icc 0 h)) :=
      (cc.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
    exact cY.comp (cq.prodMk continuous_snd)
  · intro t ht
    have hc := (inv t ht).1
    obtain ⟨perY,dy⟩ := spatial _ hc
    refine ⟨perY,?_,fun s => (dy s).1.deriv.symm ▸ (dy s).2⟩
    change ContDiff ℝ ((4:WithTop ℕ∞)+1) (Y (clock t))
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun s => (dy s).1.differentiableAt,by simp,?_⟩
    rw [show deriv (Y (clock t))=density r θ (clock t) from funext (fun s => (dy s).1.deriv)]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (S.slice _ hc)).mul contDiff_const))
  · intro t ht s
    obtain ⟨inc,val⟩ := inv _ (Ioo_subset_Icc_self ht)
    have interior : clock t∈Ioo 0 h := by
      refine ⟨lt_of_le_of_ne inc.1 ?_,lt_of_le_of_ne inc.2 ?_⟩
      · intro e
        rw [←e,Clock.elapsed,intervalIntegral.integral_same] at val
        exact ht.1.ne val
      · intro e
        rw [e] at val
        exact ht.2.ne val.symm
    apply ((move _ interior s).scomp t (rate t ht)).congr_deriv
    rw [smul_sub,smul_smul,smul_smul]
    unfold q
    change _ = (tangentRate (θ (clock t)) s/(r (clock t))^3) • tangent (positionFromPhase b r θ (clock t)) s -
      force (positionFromPhase b r θ (clock t)) s • normal (positionFromPhase b r θ (clock t)) s
    congr 1 <;> congr 1 <;> field_simp [(pr _).ne']


  · intro t ht
    obtain ⟨i,j⟩ := inv t ht
    exact ⟨i,(elapsed _).symm.trans j,fun x => ((spatial _ i).2 x).1⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.slab_from_native
