import Migration.Carrier.ProfileConstruction.OddProfiles

/-! # The embedded past chart and its quantitative switch, with all background data constructed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ProfileConstruction

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier
variable {H : Cutoff F}

/-- Explicit background on the full line. Every component carrying an inverse
time weight is extended as a whole, before solving the correction equation. -/
def profiles (H : Cutoff F) (k J : ℕ) (κ : ℝ) : Background where
  eps := timeWeight J
  cut := H.active
  y := fast k κ 0 F.y
  z := fast k κ 0 F.z
  zq := fast k κ 0 F.zq
  b := fast k κ 0 F.B
  w := evenSum F J κ 0 + oddHeat J κ Odd.height
  L := evenSum F J κ 1 + oddHeat J κ Odd.slope
  Lq := evenSum F J κ 2 + oddHeat J κ Odd.bend
  Z := oddHeat J κ Odd.slope
  bw := fast k κ (1/2) F.B
  zw := fast k κ (1/2) F.z
  iw := fast k κ (1/2) F.I
  ew := fast k κ (1/2) F.heightError
  pw := fast k κ (1/2) F.massError
  endw := damped (1/2) (evenSum F J κ 1)

theorem end_exact (H : Cutoff F) (k J : ℕ) (κ : ℝ) :
    (profiles H k J κ).L - (profiles H k J κ).Z = evenSum F J κ 1 :=
  add_sub_cancel_right _ _

theorem relative_exact (H : Cutoff F) (k J : ℕ) (κ : ℝ) :
    (profiles H k J κ).relativeSlope J κ =
      spatial sin / width J κ * (evenRatio F J κ + oddRatio J) := by
  change (width J κ)⁻¹ * (evenSum F J κ 1 + oddHeat J κ Odd.slope - depth J κ * spatial cos)=_
  rw [div_eq_mul_inv,←slope_eq,add_sub_assoc,←odd_identity J κ]
  ring

theorem angular_sign (H : Cutoff F) (k J : ℕ) (w : EvenHeat.Background.Window F N κ)
    (i : m=canonical m) : Reflected (profiles H k J κ) N m := by
  have a := pulse_signs w k 0 m
  have b := pulse_signs w k (1/2) m
  have p : Signed 1 (evenSum F J κ 0 N m) := by simpa using even_sign F J κ 0 N m
  have s : Signed (-1) (evenSum F J κ 1 N m) := by simpa using even_sign F J κ 1 N m
  have d : Signed 1 (evenSum F J κ 2 N m) := by simpa using even_sign F J κ 2 N m
  obtain ⟨u,v,r⟩ := odd_sign J κ N m
  exact ⟨Signed.constant _,H.sign_active i N,a.height,a.slope,a.bend,a.strain,
    p.add u,s.add v,d.add r,v,b.strain,b.slope,b.current,b.height_error,b.mass_error,
    damped_sign (W:=evenSum F J κ 1) s _⟩

end

/-! ## Exact matching of all sixteen fields on the closed past -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier
variable {H : Cutoff F}

theorem ends_past (A : Correction.Setup) (q : ℝ) :
    damped (1/2) (evenSum A.F A.J A.κ 1) A.N A.S t q =
      ((A.input t q).L - (A.input t q).Z)/(A.input t q).ε := by
  change damp (1/2) t*A.heat 1 t q =
    (A.heat 1 t q+A.S.Z A.e A.D t q-A.S.Z A.e A.D t q)/exp (t/2)
  rw [add_sub_cancel_right,damp,show (-(1/2:ℝ))*t= -(t/2) by ring,exp_neg,←div_eq_inv_mul]

theorem match_profiles (A : Correction.Setup) (H : Cutoff A.F)
    (i : A.S=canonical A.S) (k : ℕ) :
    Extension A (profiles H k A.J A.κ) := by
  intro t h q
  have r := A.window.pos
  obtain ⟨d,z,b⟩ := odd_past A h q
  refine ⟨weight_past h A.J A.N A.S q,?_,plain r h k A.κ A.F.y A.S q,
    plain r h k A.κ A.F.z A.S q,plain r h k A.κ A.F.zq A.S q,
    plain r h k A.κ A.F.B A.S q,congrArg (A.heat 0 t q+·) d,
    congrArg (A.heat 1 t q+·) z,congrArg (A.heat 2 t q+·) b,z,
    weighted r h k A.κ A.F.B A.S q,weighted r h k A.κ A.F.z A.S q,
    weighted r h k A.κ A.F.I A.S q,weighted r h k A.κ A.F.heightError A.S q,
    weighted r h k A.κ A.F.massError A.S q,ends_past A q⟩
  change Support _ (H.active A.N A.S t q)
  rw [H.active_eq i]
  exact physical_support A t q _ (H.pulse q)

end

/-! ## Whole-line and interior orders for the actual sum of the three heat solutions -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier
variable {H : Cutoff F}

variable [hk : Fact (2≤k)]

theorem height_bound (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-(81/100)) (profiles H k J κ).w := by
  have h := even_height F z zero_mem
  rw [damped_zero] at h
  exact h.coeff.add ((heat_height z).mono (by unfold floorPower; linarith [z.pos]))

theorem slope_bound (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-(615/1000)) (profiles H k J κ).L := by
  have h := even_slope F z zero_mem
  rw [damped_zero] at h
  exact h.coeff.add ((heat_slope z).mono (by norm_num))

theorem bend_bound (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-(42/100)) (profiles H k J κ).Lq := by
  have h := even_bend F z zero_mem
  rw [damped_zero] at h
  exact h.coeff.add ((heat_bend z).mono (by norm_num))

theorem relative_bound (H : Cutoff F) (z : Regime k J κ) :
    Fixed k 0 (-(42/100)) ((profiles H k J κ).relativeSlope J κ) := by
  have e := even_ratio F z zero_mem
  have o := odd_ratio z zero_mem
  rw [damped_zero] at e o
  rw [relative_exact]
  exact (e.add (o.mono (by norm_num))).byCoeff z.geometry.sine

theorem interior_order (a : 0<κ) : floorPower κ ≤ -1-3*κ := by
  unfold floorPower
  linarith

theorem local_height (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-1-3*κ) (H.area * (profiles H k J κ).w) := by
  change Coeff k _ (H.area * (evenSum F J κ 0 + oddHeat J κ Odd.height))
  rw [mul_add]
  exact (even_interior H z (j:=0) (by decide)).coeff.add
    ((heat_local_height H z).mono (interior_order z.pos))

theorem local_slope (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-1-3*κ) (profiles H k J κ).localSlope := by
  change Coeff k _ (H.area * (evenSum F J κ 1 + oddHeat J κ Odd.slope))
  rw [mul_add]
  exact (even_interior H z (j:=1) (by decide)).coeff.add
    ((heat_local_slope H z).mono (interior_order z.pos))

theorem local_bend (H : Cutoff F) (z : Regime k J κ) :
    Coeff k (-1-3*κ) (profiles H k J κ).localBend := by
  change Coeff k _ (H.area * (evenSum F J κ 2 + oddHeat J κ Odd.bend))
  rw [mul_add]
  exact (even_interior H z (j:=2) (by decide)).coeff.add
    ((heat_local_bend H z).mono (interior_order z.pos))

end

/-! ## Discharging the hypotheses on all nonlinear profile data -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier
variable {H : Cutoff F}

variable [hk : Fact (2≤k)]

theorem profile_bounds (H : Cutoff F) (z : Regime k J κ) :
    ProfileBounds k J κ (profiles H k J κ) := by
  have h := pulse_bounds F z zero_mem
  have v := pulse_bounds F z half_mem
  have s := z.range.2
  have g : Coeff k (-κ) (depth J κ * spatial sin) :=
    z.geometry.time.mul (Coeff.sine k) (by linarith)
  refine ⟨weight_coeff z,H.active_bound k,h.density,h.slope,h.bend,relative_bound H z,?_,?_,
    local_slope H z,local_bend H z,heat_slope z,v.density,v.slope,v.current,
    v.height_error,v.mass_error,even_slope F z half_mem,?_⟩
  · exact ((h.height.coeff.mono (by linarith : -1-κ≤ -κ)).add
      ((height_bound H z).mono (by linarith))).sub g
  · exact ((bend_bound H z).mono (by linarith)).add g
  · rw [end_exact]
    simpa only [damped_zero] using even_ends F z zero_mem

theorem end_estimate (H : Cutoff F) (z : Regime k J κ) :
    (profiles H k J κ).EndEstimate k J κ :=
  even_ends F z half_mem

/-- The pulse and all three slow profiles determine a real corrected chart
on the canonical band for every sufficiently large scale. -/
theorem on_band (H : Cutoff F) (z : Regime k J κ) :
    ∀ᶠ N in atTop, ∀ w : EvenHeat.Background.Window F N κ, ∀ m : SlowHeat.Band,
      m.m=count N → m=canonical m →
      let A : Correction.Setup := ⟨F,m,N,κ,J,w,by have := z.order; omega⟩
      ∃ x s, Solved k J κ N m (profiles H k J κ) x s ∧ Realized A s := by
  filter_upwards [embedded F z (profile_bounds H z) (end_estimate H z)] with N h w m i r
  let A : Correction.Setup := ⟨F,m,N,κ,J,w,by have := z.order; omega⟩
  exact h.2 A rfl rfl rfl rfl i (match_profiles A H r k) (angular_sign H k J w r)

theorem actual_chart (H : Cutoff F) (z : Regime k J κ) :
    ∀ᶠ N in atTop, ∃ A : Correction.Setup, A.F=F ∧ A.N=N ∧ A.κ=κ ∧ A.J=J ∧
      A.S.m=count N ∧ A.S=canonical A.S ∧
      ∃ x s, Solved k J κ N A.S (profiles H k J κ) x s ∧ Realized A s := by
  filter_upwards [on_band H z,EvenHeat.Background.eventually_window F z.pos z.range.2]
    with N h w
  let m := SlowHeat.smoothBand (count N) (count_pos w.pos)
  exact ⟨⟨F,m,N,κ,J,w,by have := z.order; omega⟩,rfl,rfl,rfl,rfl,rfl,rfl,h w m rfl rfl⟩

end

/-! ## An embedded chart attaining the stated terminal bounds for each large even frequency -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier
open TimeSynthesis (LogBound)
variable {N κ α t q a b C l ε : ℝ} {k J j ℓ : ℕ}
variable {f : Pulse.Profile} {F : Pulse.Family} {m : SlowHeat.Band}
variable {g : ℝ → ℝ} {W U : Coefficient} {X : Field} {A : Correction.Setup}
open HeatFourier
variable {H : Cutoff F}

theorem terminal_chart [hk : Fact (2≤k)] (H : Cutoff F) (z : Regime k J κ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ A : Correction.Setup, A.F=F ∧ A.N=n ∧ A.κ=κ ∧ A.J=J ∧
      A.S.m=count n ∧ A.S=canonical A.S ∧
      ∃ x s, Solved k J κ n A.S (profiles H k J κ) x s ∧ Realized A s ∧
      ∃ G, Correction.Target F A.S n κ ((Correction.total A (path s)).y 0) G := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (actual_chart H z),
    Correction.eventually_target F z.pos z.range.2 (by norm_num : (0:ℝ)≤8) 1] with n h w e
  obtain ⟨A,f,a,b,j,i,c,x,s,u,v⟩ := h
  refine ⟨A,f,a,b,j,i,c,x,s,u,v,?_⟩
  have y := v.error 0 le_rfl
  rw [a,b] at y
  have d : (Correction.total A (path s)).y 0 =
      EvenHeat.Background.past F A.S n κ J 0 + (fun q => (path s 0 q).Y) := by
    rw [Correction.curve_eq,f,a,b,j]
    simp [Correction.scale]
  rw [d]
  exact ⟨_,w.2 e A.S i J _ y⟩

/-- No abstract input or Fourier bounds occur as hypotheses. The chart has
its exact spatial and time laws, is regular and simple at every past slice,
and realizes (4.1) with the two errors in (4.2). -/
theorem terminal_fields (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ S : SlowHeat.Band, S.m=count n ∧
      ∃ X : Correction.Fields, X.Admissible ∧
        (∀ t≤0, EvenHeat.Background.Embedded (X.y t) (base n κ)) ∧
        ∃ G, Correction.Target F S n κ (X.y 0) G := by
  let _ : Fact (2≤(2:ℕ)) := ⟨le_rfl⟩
  obtain ⟨H⟩ := cutoff_exists F
  have z : Regime 2 57 κ := ⟨by decide,a,a.le,b⟩
  filter_upwards [terminal_chart H z] with n w e
  obtain ⟨A,_,r,u,_,i,_,_,s,_,v,h⟩ := w e
  refine ⟨A.S,i,Correction.total A (path s),v.admissible,?_,h⟩
  intro t y
  have d := v.safe.embedded v.solves y
  rwa [Correction.Setup.e,r,u] at d

theorem localized_chart {c w : ℝ} (p : 0<w) (r : 0<c-w) (u : c+w<π/2)
    (a : 0<κ) (b : κ≤1/10000) :
    ∃ F : Pulse.Family, F.A.K = Icc (c-w) (c+w) ∧ F.A.D c=1 ∧
      ∀ᶠ n : ℕ in atTop, Even n → ∃ S : SlowHeat.Band, S.m=count n ∧
        ∃ X : Correction.Fields, X.Admissible ∧
          (∀ t≤0, EvenHeat.Background.Embedded (X.y t) (base n κ)) ∧
          ∃ G, Correction.Target F S n κ (X.y 0) G := by
  obtain ⟨E,d,s⟩ := Pulse.Envelope.localized c w p r u
  obtain ⟨F,h⟩ := Pulse.build E
  exact ⟨F,by rwa [h],by rwa [h],terminal_fields F a b⟩

end

end ProfileConstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ProfileConstruction.angular_sign
#print axioms MigrationGeometry.Carrier.ProfileConstruction.relative_exact
#print axioms MigrationGeometry.Carrier.ProfileConstruction.end_exact
#print axioms MigrationGeometry.Carrier.ProfileConstruction.ends_past
#print axioms MigrationGeometry.Carrier.ProfileConstruction.match_profiles
#print axioms MigrationGeometry.Carrier.ProfileConstruction.height_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.slope_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.bend_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.relative_bound
#print axioms MigrationGeometry.Carrier.ProfileConstruction.local_height
#print axioms MigrationGeometry.Carrier.ProfileConstruction.local_slope
#print axioms MigrationGeometry.Carrier.ProfileConstruction.local_bend
#print axioms MigrationGeometry.Carrier.ProfileConstruction.profile_bounds
#print axioms MigrationGeometry.Carrier.ProfileConstruction.end_estimate
#print axioms MigrationGeometry.Carrier.ProfileConstruction.on_band
#print axioms MigrationGeometry.Carrier.ProfileConstruction.actual_chart
#print axioms MigrationGeometry.Carrier.ProfileConstruction.terminal_chart
#print axioms MigrationGeometry.Carrier.ProfileConstruction.terminal_fields
#print axioms MigrationGeometry.Carrier.ProfileConstruction.localized_chart
