import LengthGrowth.ActualFlow.PhysicalNormalHessian
import LengthGrowth.ActualFlow.AngularSpeedTail

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

private theorem sixth_mass_pos {t:ℝ} (ht:0≤t) : 0<c.curvatureSixthMass t := by
  have h := (c.physical_sixth_moment_control ht).1
  have pos : 0<8*(c.energy t)^3 := by positivity [c.energy_pos ht]
  exact pos_of_mul_pos_right (pos.trans_le h) (sq_nonneg _)

private theorem nonnegative_hessian_cost {t:ℝ} (ht:0≤t)
    (stable:0≤c.curvatureNormalEnergyHessian ht) :
    8*(c.energy t)^3 ≤ 400*c.dissipation t*(c.length t)^2 := by
  have pair := c.physical_sixth_moment_control ht
  have small : c.curvatureSixthMass t ≤ 400*c.dissipation t := by
    by_contra! h
    have test := pair.2 h.le
    linarith only [test,stable,c.sixth_mass_pos ht]
  exact pair.1.trans (by simpa only [mul_comm (c.length t ^ 2)] using
    mul_le_mul_of_nonneg_left small (sq_nonneg (c.length t)))

/-- On every actual trajectory, the times when the curvature-normal second
variation is nonnegative have finite weighted measure E^3/L^2 dt. -/
theorem nonnegative_hessian_weighted_integrable (flow : c.IsNormalFEF) {a:ℝ} (ha:0<a) :
    IntegrableOn (fun t=>(c.energy t)^3/(c.length t)^2)
      {t:ℝ | a<t ∧ ∃ht:0≤t, 0≤c.curvatureNormalEnergyHessian ht} := by
  let S := {t:ℝ | a<t ∧ ∃ht:0≤t,0≤c.curvatureNormalEnergyHessian ht}
  let H := {t∈Ici a | 8*(c.energy t)^3≤400*c.dissipation t*(c.length t)^2}
  have sub : Ici a⊆Ici (0:ℝ) := Ici_subset_Ici.mpr ha.le
  have ce := c.energy_continuousOn.mono sub
  have cd := c.dissipation_continuousOn.mono sub
  have cl := c.length_continuousOn.mono sub
  have hm : MeasurableSet H := (isClosed_Ici.isClosed_le ((ce.pow 3).const_mul 8)
    ((cd.const_mul 400).mul (cl.pow 2))).measurableSet
  have cmp : S⊆H := by
    rintro t ⟨at',ht,st⟩
    exact ⟨at'.le,c.nonnegative_hessian_cost ht st⟩
  have ch : H⊆Ici a := fun _ h=>h.1
  have ms := (((ce.pow 3).div (cl.pow 2)
    (fun t ht=>pow_ne_zero _ (c.length_pos (sub ht)).ne')).mono ch).aestronglyMeasurable (μ:=volume) hm
  have tail : IntegrableOn (fun t=>50*c.dissipation t) (Ioi (a/2)) :=
    (c.force_dissipation_tail_integrable flow (half_pos ha)).const_mul 50
  have dom : IntegrableOn (fun t=>50*c.dissipation t) H :=
    tail.mono_set
      (fun t ht=>lt_of_lt_of_le (half_lt_self ha) ht.1)
  apply IntegrableOn.mono_set (s:=S) (t:=H) _ cmp
  apply dom.mono' ms
  apply ae_restrict_of_forall_mem hm
  intro t ht
  change ‖c.energy t^3/c.length t^2‖≤50*c.dissipation t
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (c.energy_nonneg t) 3) (sq_nonneg _))]
  apply (div_le_iff₀ (sq_pos_of_pos (c.length_pos (sub ht.1)))).mpr
  linarith only [ht.2]

private theorem eventual_length_square_linear (flow:c.IsNormalFEF) {b:ℝ} (hb:0<b) :
    ∀ᶠt in atTop, (c.length t)^2≤b*t := by
  have ev := (c.length_div_sqrt_tendsto_zero flow).eventually (Iio_mem_nhds (Real.sqrt_pos.mpr hb))
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with t h ht
  have h' := (div_lt_iff₀ (Real.sqrt_pos.mpr ht)).mp (show c.length t/Real.sqrt t<Real.sqrt b from h)
  have sq := pow_le_pow_left₀ (c.length_nonneg t) h'.le 2
  simpa only [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt ht.le] using sq

theorem nonnegative_hessian_log_integrable_of_energy_floor (flow:c.IsNormalFEF) {e:ℝ}
    (ep:0<e) (floor:∀t≥0,e≤c.energy t) :
    ∃a>0, IntegrableOn (fun t:ℝ=>1/t)
      {t:ℝ | a<t ∧ ∃ht:0≤t,0≤c.curvatureNormalEnergyHessian ht} := by
  obtain ⟨T,cap⟩ := eventually_atTop.mp (c.eventual_length_square_linear flow (by norm_num : (0:ℝ)<1))
  let a := max T 1
  have ap : 0<a := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let C := 50/e^3
  let H := {t∈Ici a | 1≤C*c.dissipation t*t}
  have cd := c.dissipation_continuousOn.mono (show Ici a⊆Ici 0 from Ici_subset_Ici.mpr ap.le)
  have hm : MeasurableSet H :=
    (isClosed_Ici.isClosed_le continuousOn_const ((cd.const_mul C).mul continuousOn_id)).measurableSet
  have sub : {t:ℝ | a<t ∧ ∃ht:0≤t,0≤c.curvatureNormalEnergyHessian ht} ⊆ H := by
    rintro t ⟨at',ht,st⟩
    refine ⟨at'.le,?_⟩
    have l : c.length t^2≤t := by simpa using cap t ((le_max_left T 1).trans at'.le)
    have bd := c.nonnegative_hessian_cost ht st
    have low := pow_le_pow_left₀ ep.le (floor t ht) 3
    have cmp := mul_le_mul_of_nonneg_left l (show 0≤400*c.dissipation t by positivity [c.dissipation_nonneg t])
    dsimp only [C]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos ep 3)).mpr
    linarith only [low,bd,cmp]
  have far : IntegrableOn (fun t=>C*c.dissipation t) (Ioi (a/2)) :=
    (c.force_dissipation_tail_integrable flow (half_pos ap)).const_mul C
  have dom : IntegrableOn (fun t=>C*c.dissipation t) H :=
    far.mono_set (fun t ht=>lt_of_lt_of_le (half_lt_self ap) ht.1)
  refine ⟨a,ap,IntegrableOn.mono_set (t:=H) ?_ sub⟩
  apply dom.mono' (by fun_prop)
  apply ae_restrict_of_forall_mem hm
  intro t ht
  have tp := ap.trans_le ht.1
  rw [Real.norm_of_nonneg (one_div_pos.mpr tp).le]
  exact (div_le_iff₀ tp).mpr ht.2

/-- A persistent positive bending-energy floor forces negative curvature-normal
second variation on every sufficiently late doubling interval. The dissipation
at the selected time can be any prescribed small fraction of the sixth moment. -/
theorem dyadic_negative_hessian_of_energy_floor (flow:c.IsNormalFEF) {e C:ℝ}
    (ep:0<e) (cp:0<C) (floor:∀t≥0,e≤c.energy t) :
    ∀ᶠs in atTop, ∃u∈Icc s (2*s), ∃ht:0≤u, C*c.dissipation u<c.curvatureSixthMass u ∧
      c.curvatureNormalEnergyHessian ht≤-(1/80:ℝ)*c.curvatureSixthMass u := by
  let K := max C 400
  have kp : 0<K := lt_of_lt_of_le cp (le_max_left ..)
  let b := e^3/(K*(c.energy 0+1))
  have e0 := c.energy_nonneg 0
  have bp : 0<b := div_pos (pow_pos ep _) (mul_pos kp (by linarith))
  have eq : b*(K*(c.energy 0+1))=e^3 := div_mul_cancel₀ _ (mul_pos kp (by linarith)).ne'
  obtain ⟨T,cap⟩ := eventually_atTop.mp (c.eventual_length_square_linear flow bp)
  filter_upwards [eventually_gt_atTop (max T 0)] with s hs
  have sp : 0<s := lt_of_le_of_lt (le_max_right _ _) hs
  have st : s<2*s := by linarith
  have cont := c.dissipation_continuousOn.mono (show Icc s (2*s)⊆Ici 0 from fun _ h=>sp.le.trans h.1)
  obtain ⟨u,hu,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr st.le) cont
  have up := sp.trans_le hu.1
  have ave := intervalIntegral.integral_mono_on (μ:=volume) st.le (intervalIntegrable_const (c:=c.dissipation u))
    (cont.intervalIntegrable_of_Icc st.le) (fun v hv=>mn hv)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ave
  have law := c.energy_add_integral_dissipation flow sp.le st.le
  have cost : s*c.dissipation u≤c.energy 0 := by
    linarith only [ave,law,c.energy_nonneg (2*s),c.energy_le_of_le flow le_rfl sp.le]
  have lower := (c.physical_sixth_moment_control up.le).1
  have en := pow_le_pow_left₀ ep.le (floor u up.le) 3
  have height := (cap u ((le_max_left T 0).trans (hs.le.trans hu.1))).trans
    (mul_le_mul_of_nonneg_left hu.2 bp.le)
  have small : K*c.dissipation u<c.curvatureSixthMass u := by
    by_contra! bad
    have bound := mul_le_mul height bad (c.sixth_mass_pos up.le).le (by positivity : 0≤b*(2*s))
    have spent := mul_le_mul_of_nonneg_left cost (mul_nonneg bp.le kp.le)
    nlinarith only [lower,en,bound,spent,eq,mul_pos bp kp,pow_pos ep 3]
  have d := c.dissipation_nonneg u
  exact ⟨u,hu,up.le,(mul_le_mul_of_nonneg_right (le_max_left C 400) d).trans_lt small,
    (c.physical_sixth_moment_control up.le).2 ((mul_le_mul_of_nonneg_right (le_max_right C 400) d).trans small.le)⟩

theorem length_energy_tenth_antitone_of_nonnegative_hessian (flow:c.IsNormalFEF) {T:ℝ}
    (ht:0≤T) (stable:∀u (hu:T<u),0≤c.curvatureNormalEnergyHessian (ht.trans hu.le)) :
    AntitoneOn (fun u=>c.length u*c.energy u^10) (Ici T) := by
  have sub := Ici_subset_Ici.mpr ht
  have der (x:ℝ) (hx:T<x) := (c.length_hasDerivAt_normal flow (ht.trans_lt hx)).mul
    ((c.energy_hasDerivAt_normal flow (ht.trans_lt hx)).pow 10)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (((c.length_continuousOn.mono sub).mul (c.energy_continuousOn.pow 10|>.mono sub)))
  · rw [interior_Ici]
    exact fun u hu => (der u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu
    have up := ht.trans (show T<u from hu).le
    have bd := c.nonnegative_hessian_cost up (stable u hu)
    have v := c.lengthRate_sq_le up
    have dp := c.dissipation_nonneg u
    have ep := c.energy_nonneg u
    have lp := c.length_nonneg u
    have sign : c.energy u*c.lengthRate u≤10*c.length u*c.dissipation u := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (c.energy u)),
        mul_le_mul_of_nonneg_right bd dp]
    rw [(der u hu).deriv]
    change c.lengthRate u*c.energy u^10+c.length u*(10*c.energy u^9*(-c.dissipation u))≤0
    nlinarith only [mul_le_mul_of_nonneg_right sign (pow_nonneg ep 9)]

/-- Eventual nonnegativity of the curvature-normal Hessian bounds length by
O(t^(5/11)), quantitatively at every time after the starting slice. -/
theorem length_five_elevenths_of_nonnegative_hessian (flow:c.IsNormalFEF) {T:ℝ}
    (hT:0≤T) (stable:∀u (hu:T<u),0≤c.curvatureNormalEnergyHessian (hT.trans hu.le))
    {t:ℝ} (ht:T≤t) :
    c.length t≤2*c.length T ∨
      c.length t^11≤2048*c.length T*c.energy T^10*(t-T)^5 := by
  by_cases small : c.length t≤2*c.length T
  · exact Or.inl small
  right
  have half : c.length t/2∈Icc (c.length T) (c.length t) :=
    ⟨by linarith,by linarith [c.length_pos (hT.trans ht)]⟩
  have sub : Icc T t⊆Ici 0 := fun x hx=>hT.trans hx.1
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht (c.length_continuousOn.mono sub) half
  have sec := c.secant_sq_le_energy_drop flow (sub hs) hs.2
  rw [show c.length t-c.length s=c.length s by linarith only [eq]] at sec
  have sq : c.length s^2 ≤ (t-T)*c.energy s^2 := by
    nlinarith only [sec,mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (c.energy t)),
      mul_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg (c.energy s))]
  have pot := c.length_energy_tenth_antitone_of_nonnegative_hessian flow hT stable
    self_mem_Ici hs.1 hs.1
  change c.length s*c.energy s^10≤c.length T*c.energy T^10 at pot
  have pow := pow_le_pow_left₀ (sq_nonneg (c.length s)) sq 5
  rw [mul_pow,←pow_mul,←pow_mul] at pow
  have prod := mul_le_mul_of_nonneg_left pow (c.length_nonneg s)
  have stop := mul_le_mul_of_nonneg_right pot (pow_nonneg (sub_nonneg.mpr ht) 5)
  have fin : c.length s^11≤c.length T*c.energy T^10*(t-T)^5 := by
    calc
      _ = c.length s*c.length s^10 := by ring
      _ ≤ c.length s*((t-T)^5*c.energy s^10) := prod
      _ = c.length s*c.energy s^10*(t-T)^5 := by ring
      _ ≤ _ := stop
  rw [eq] at fin
  calc
    _ = 2048*(c.length t/2)^11 := by ring
    _ ≤ 2048*(c.length T*c.energy T^10*(t-T)^5) :=
      mul_le_mul_of_nonneg_left fin (by norm_num)
    _ = _ := by ring

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.nonnegative_hessian_weighted_integrable
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.dyadic_negative_hessian_of_energy_floor
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.nonnegative_hessian_log_integrable_of_energy_floor
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.length_five_elevenths_of_nonnegative_hessian
