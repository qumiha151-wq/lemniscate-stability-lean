import Migration.Carrier.GraphTrack

/-! # Width and energy expansions along continuous families of periodic directions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
variable {W : ℝ → Jet} {r t x : ℝ}

/-- Only continuity of two spatial derivatives at the reference parameter is used. -/
structure Directions (W : ℝ → Jet) : Prop where
  per : ∀ r, Function.Periodic (W r).v (2*π)
  v : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (W z.1).v z.2) (0,x)
  u : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (W z.1).u z.2) (0,x)
  w : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (W z.1).w z.2) (0,x)

variable (d : Directions W)
include d

theorem Directions.slope (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => (W z.1).angularSlope z.1 z.2) (0,x) := by
  let a := fun z : ℝ × ℝ => (W z.1).along z.1 z.2
  let b := fun z : ℝ × ℝ => (W z.1).across z.1 z.2
  have h : a (0,x) ≠ 0 := by simp [a]
  have l : ContinuousAt a (0,x) :=
    continuousAt_const.sub (continuousAt_fst.mul
      ((k_cont.comp continuous_snd).continuousAt.mul (d.v x)))
  have c : ContinuousAt b (0,x) := continuousAt_fst.mul (d.u x)
  have f : ContinuousAt (dslope arctan 0) (b (0,x) / a (0,x)) := by
    simp only [a,b,Jet.across_zero,zero_div]
    exact continuousAt_dslope_same.mpr (hasDerivAt_arctan 0).differentiableAt
  exact ((d.u x).div l h).mul (f.comp (f:=b/a) (x:=(0,x)) (c.div l h))

theorem Directions.width_d :
    HasDerivAt (fun r => width ((W r).angle r)) (W 0).jump 0 := by
  have u := width_derivative (F:=fun r => (W r).angle r) (G:=fun r => (W r).angularSlope r)
    d.slope (fun r => (W r).angularSlope_eq r)
    (by rw [Jet.slope_zero]; exact Jet.periodic_d (W 0).dv (d.per 0))
  rw [Jet.slope_zero] at u
  exact u

theorem Directions.lower_width (j : (W 0).jump < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), width ((W r).angle r) < π := by
  have e := eventually_decreases d.width_d j
  rw [Jet.angle_zero,width_wave] at e
  exact e

end

/-! ## A cell integral depending on two real parameters -/

section
variable {W : ℝ → Jet} {r t x : ℝ}

abbrev Parameters := ℝ × ℝ

theorem near_cell {P : Parameters → ℝ → Prop}
    (u : ∀ x ∈ Carrier.cell, ∀ᶠ z : Parameters × ℝ in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:Parameters), ∀ x ∈ Carrier.cell, P t x := by
  let A := {z : Parameters × ℝ | P z.1 z.2}
  have j : {(0:Parameters)} ×ˢ Carrier.cell ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨a,b⟩
    have q : t = 0 := a
    subst t
    exact mem_interior_iff_mem_nhds.mpr (u x b)
  obtain ⟨v,w,o,_,a,b,d⟩ :=
    generalized_tube_lemma isCompact_singleton cell_compact isOpen_interior j
  filter_upwards [o.mem_nhds (a (mem_singleton _))] with t e x r
  change (t,x) ∈ A
  exact interior_subset (d (show (t,x) ∈ v ×ˢ w from ⟨e,b r⟩))

theorem integral_cont {F : Parameters → ℝ → ℝ}
    (c : ∀ x, ContinuousAt (Function.uncurry F) (0,x))
    (e : ∀ᶠ z in 𝓝 (0:Parameters), Continuous (F z)) :
    ContinuousAt (fun z => ∫ s in (0:ℝ)..2*π, F z s) 0 := by
  unfold ContinuousAt
  simp only [intervalIntegral.integral_of_le period_pos.le]
  have b : ∀ᶠ z in 𝓝 (0:Parameters), ∀ x ∈ Carrier.cell, ‖F z x‖ ≤ ‖F 0 x‖ + 1 := by
    apply near_cell
    intro x _
    have a : ContinuousAt (fun z : Parameters × ℝ => ‖F 0 z.2‖ + 1) (0,x) :=
      (e.self_of_nhds.norm.comp continuous_snd).continuousAt.add continuousAt_const
    exact ((c x).norm.eventually_lt a (lt_add_one _)).mono fun _ h => h.le
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F 0 x‖ + 1)
    (e.mono fun _ h => h.aestronglyMeasurable) ?_
    ((e.self_of_nhds.norm.add continuous_const).integrableOn_Ioc) ?_
  · filter_upwards [b] with z p
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
    exact p x (Ioc_subset_Icc_self h)
  exact Eventually.of_forall fun x => (c x).comp (x:=0) (f:=fun z => (z,x))
    (continuousAt_id.prodMk continuousAt_const)

end

/-! ## A common regular neighborhood for all intermediate normal graphs -/

section
variable {W : ℝ → Jet} {r t x : ℝ}

variable (d : Directions W)
include d

theorem Directions.along (x : ℝ) :
    ContinuousAt (fun z : Parameters × ℝ => (W z.1.1).along z.1.2 z.2) (0,x) := by
  have v := (d.v x).comp (x:=((0:Parameters),x)) (f:=fun z => (z.1.1,z.2))
    (continuousAt_fst.fst.prodMk continuousAt_snd)
  exact continuousAt_const.sub (continuousAt_fst.snd.mul
    ((k_cont.comp continuous_snd).continuousAt.mul v))

theorem Directions.regular :
    ∀ᶠ z in 𝓝 (0:Parameters), ∀ x, 0 < (W z.1).along z.2 x := by
  have e : ∀ᶠ z in 𝓝 (0:Parameters), ∀ x ∈ Carrier.cell, 0 < (W z.1).along z.2 x := by
    apply near_cell
    intro x _
    exact (d.along x).eventually (lt_mem_nhds (by simp))
  filter_upwards [e] with z k₀ s
  have q : Function.Periodic ((W z.1).along z.2) (2*π) := fun x => by
    simp only [Jet.along,k_period x,d.per z.1 x]
  obtain ⟨x,y,m⟩ := q.exists_mem_Ico period_pos s 0
  rw [zero_add] at y
  rw [m]
  exact k₀ x (Ico_subset_Icc_self y)

theorem Directions.regular_near :
    ∀ᶠ z in 𝓝 (0:Parameters), ∀ᶠ y in 𝓝 z.2, ∀ x, 0 < (W z.1).along y x := by
  filter_upwards [d.regular.eventually_nhds] with z e
  exact (continuousAt_const.prodMk continuousAt_id :
    ContinuousAt (fun t => (z.1,t)) z.2).eventually e

end

/-! ## Joint continuity of the second variation for a moving direction -/

section
variable {W : ℝ → Jet} {r t x : ℝ}

variable (d : Directions W)
include d

theorem Directions.density (x : ℝ) :
    ContinuousAt (fun z : Parameters × ℝ => (W z.1.1).density2 z.1.2 z.2) (0,x) := by
  let z₀ : Parameters × ℝ := (0,x)
  let L (z : Parameters × ℝ) := W z.1.1
  have v :=
    (d.v x).comp (x:=z₀) (f:=fun z : Parameters × ℝ => (z.1.1,z.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)
  have u :=
    (d.u x).comp (x:=z₀) (f:=fun z : Parameters × ℝ => (z.1.1,z.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)
  have w :=
    (d.w x).comp (x:=z₀) (f:=fun z : Parameters × ℝ => (z.1.1,z.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)
  have k₀ := (k_cont.comp continuous_snd).continuousAt (x:=z₀)
  have p₀ := (p_cont.comp continuous_snd).continuousAt (x:=z₀)
  have r := (continuous_fst.snd).continuousAt (x:=z₀)
  have a := d.along x
  have b := r.mul u
  have f := (k₀.mul v).neg
  have g := ((p₀.mul v).add (k₀.mul u)).neg
  have z := (f.mul w).sub (u.mul g)
  have q := (a.pow 2).add (b.pow 2)
  have m : ContinuousAt (fun z => (L z).metric1 z.1.2 z.2) z₀ :=
    continuousAt_const.mul ((a.mul f).add (b.mul u))
  have n : ContinuousAt (fun z => (L z).metric2 z.2) z₀ :=
    continuousAt_const.mul ((f.pow 2).add (u.pow 2))
  have j : ContinuousAt (fun z => (L z).det z.1.2 z.2) z₀ :=
    ((k₀.mul q).add (r.mul w)).add ((r.pow 2).mul z)
  have h : ContinuousAt (fun z => (L z).det1 z.1.2 z.2) z₀ :=
    ((k₀.mul m).add w).add ((continuousAt_const.mul r).mul z)
  have y : ContinuousAt (fun z => (L z).detD z.2) z₀ :=
    (k₀.mul n).add (continuousAt_const.mul z)
  have s : ContinuousAt (fun z => (L z).speed z.1.2 z.2) z₀ := q.sqrt
  have e : (L z₀).speed z₀.1.2 z₀.2 ≠ 0 := by simp [z₀]
  have c : ContinuousAt (fun z => (L z).speed1 z.1.2 z.2) z₀ :=
    m.div (continuousAt_const.mul s) (mul_ne_zero two_ne_zero e)
  have i : ContinuousAt (fun z => (L z).speed2 z.1.2 z.2) z₀ :=
    ((n.div_const 2).sub (c.pow 2)).div s e
  have t : ContinuousAt (fun z => (L z).factor z.1.2 z.2) z₀ :=
    continuousAt_const.div (s.pow 5) (pow_ne_zero _ e)
  have t₁ : ContinuousAt (fun z => (L z).factor1 z.1.2 z.2) z₀ :=
    (continuousAt_const.mul c).div (s.pow 6) (pow_ne_zero _ e)
  have t₂ : ContinuousAt (fun z => (L z).factor2 z.1.2 z.2) z₀ :=
    ((continuousAt_const.mul (c.pow 2)).div (s.pow 7) (pow_ne_zero _ e)).sub
      ((continuousAt_const.mul i).div (s.pow 6) (pow_ne_zero _ e))
  exact ((((h.pow 2).add (j.mul y)).mul t).add
    (((continuousAt_const.mul j).mul h).mul t₁)).add (((j.pow 2).div_const 2).mul t₂)

end

/-! ## A uniform second order expansion by applying Rolle twice -/

section
variable {W : ℝ → Jet} {r t x : ℝ}

theorem close_interval {P : Parameters → Prop} (u : ∀ᶠ z in 𝓝 (0:Parameters), P z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) r, P (r,t) := by
  obtain ⟨ε,k,h⟩ := Metric.mem_nhds_iff.mp u
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds k : Iio ε ∈ 𝓝 (0:ℝ)) |>
    mem_nhdsWithin_of_mem_nhds] with r a b t m
  apply h
  rw [Metric.mem_ball,Prod.dist_eq]
  change max (dist r 0) (dist t 0) < ε
  rw [Real.dist_0_eq_abs,Real.dist_0_eq_abs,abs_of_pos (show 0 < r from a),
    abs_of_nonneg m.1,max_eq_left m.2]
  exact b

theorem second_ratio {f g h : ℝ → ℝ} (p : 0 < r) (a : g 0 = 0)
    (d : ∀ t ∈ Icc 0 r, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t) :
    ∃ t ∈ Icc 0 r, (f r - f 0)/r^2 = h t / 2 := by
  let c := (f r - f 0)/r^2
  let F := fun t => f t - c*t^2
  let G := fun t => g t - 2*c*t
  have i (t : ℝ) (b : t ∈ Icc 0 r) : HasDerivAt F (G t) t := by
    apply ((d t b).1.sub (((hasDerivAt_id' t).pow 2).const_mul c)).congr_deriv
    simp only [Nat.cast_ofNat,G]
    ring
  have j (t : ℝ) (b : t ∈ Icc 0 r) : HasDerivAt G (h t - 2*c) t := by
    exact ((d t b).2.sub ((hasDerivAt_id' t).const_mul (2*c))).congr_deriv (by rw [mul_one])
  have l : F 0 = F r := by
    simp only [F,c,div_mul_cancel₀ _ (pow_ne_zero 2 p.ne'),zero_pow (by decide : 2 ≠ 0)]
    ring
  obtain ⟨s,b,w⟩ := exists_hasDerivAt_eq_zero p
    (fun t m => (i t m).continuousAt.continuousWithinAt) l
    (fun t m => i t (Ioo_subset_Icc_self m))
  have u : Icc 0 s ⊆ Icc 0 r := Icc_subset_Icc_right b.2.le
  obtain ⟨t,e,z⟩ := exists_hasDerivAt_eq_zero (f:=G) (f':=fun t => h t-2*c) b.1
    (fun t m => (j t (u m)).continuousAt.continuousWithinAt)
    (by rw [w]; simp [G,a]) (fun t m => j t (u (Ioo_subset_Icc_self m)))
  exact ⟨t,u (Ioo_subset_Icc_self e), show c = _ by linarith⟩

end

/-! ## The quadratic variation for a continuous family of directions -/

section
variable {W : ℝ → Jet} {r t x : ℝ}

variable (d : Directions W)
include d

def integral2 (W : ℝ → Jet) (z : Parameters) :=
  ∫ s in (0:ℝ)..2*π, (W z.1).density2 z.2 s

theorem Directions.integral :
    ContinuousAt (integral2 W) 0 ∧ integral2 W 0 = (W 0).energy := by
  refine ⟨integral_cont (F:=fun z => (W z.1).density2 z.2) d.density ?_,
    ((W 0).bend_second (d.per 0)).unique ((W 0).hessian (d.per 0))⟩
  filter_upwards [d.regular] with z u
  exact section_cont (F:=(W z.1).density2) (fun x => ((W z.1).density_cont (u x)).2.2)

theorem Directions.variation :
    Tendsto (fun r => ((W r).bend r - stress*step)/r^2) (𝓝[>] (0:ℝ))
      (𝓝 ((W 0).energy / 2)) := by
  obtain ⟨h,e⟩ := d.integral
  rw [← e]
  apply tendsto_def.mpr
  intro s m
  have j : ∀ᶠ z in 𝓝 (0:Parameters), integral2 W z / 2 ∈ s :=
    (h.div_const 2).eventually m
  filter_upwards [self_mem_nhdsWithin,close_interval d.regular_near,
    close_interval j] with r p l u
  have q := d.per r
  have z : (W r).bend1 0 = 0 := ((W r).bend_d ((W r).regular_near q)).unique
    ((W r).first_variation q)
  obtain ⟨t,i,b⟩ := second_ratio (f:=(W r).bend) (g:=(W r).bend1)
    (h:=fun t => integral2 W (r,t)) (show 0 < r from p) z
    (fun t a => ⟨(W r).bend_d (l t a),(W r).bend1_d (l t a)⟩)
  rw [Jet.initial_energy] at b
  change ((W r).bend r - stress*step)/r^2 ∈ s
  rw [b]
  exact u t i

theorem Directions.lower_energy (n : (W 0).energy < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (W r).bend r * step < barrier π := by
  filter_upwards [d.variation.eventually (gt_mem_nhds (div_neg_of_neg_of_pos n two_pos)),
    self_mem_nhdsWithin] with r e p
  have h := (div_lt_iff₀ (sq_pos_of_pos (show 0 < r from p))).mp e
  rw [zero_mul] at h
  rw [sharp,pow_two,← mul_assoc]
  exact mul_lt_mul_of_pos_right (sub_neg.mp h) step_pos

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Directions.width_d
#print axioms MigrationGeometry.Carrier.Departure.Directions.lower_width
#print axioms MigrationGeometry.Carrier.Departure.integral_cont
#print axioms MigrationGeometry.Carrier.Departure.Directions.regular
#print axioms MigrationGeometry.Carrier.Departure.Directions.density
#print axioms MigrationGeometry.Carrier.Departure.second_ratio
#print axioms MigrationGeometry.Carrier.Departure.Directions.variation
#print axioms MigrationGeometry.Carrier.Departure.Directions.lower_energy
