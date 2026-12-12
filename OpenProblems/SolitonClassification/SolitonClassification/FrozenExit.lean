import SolitonClassification.FrozenIncoming

/-! A positive uniform curvature bound after any interior angle forces
a finite first crossing of the opposite tangent. -/

noncomputable section
open Filter Set Real
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Incoming

variable {z : Orbit} (u : Incoming z)

private theorem exit_growth {a b c : ℝ} (ab : a ≤ b)
    (lower : ∀ t ∈ Icc a b, c ≤ z.k t) :
    c*(b-a) ≤ u.θ b-u.θ a := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (u.dθ t).continuousAt.continuousWithinAt)
    (fun t _ => (u.dθ t).differentiableAt.differentiableWithinAt)
    _ a (left_mem_Icc.mpr ab) b (right_mem_Icc.mpr ab) ab
  intro t ht
  rw [(u.dθ t).deriv]
  exact lower t (interior_subset ht)

private theorem exit_cosine {t : ℝ} (lo : 0 < t) (hi : t ≤ π) :
    1 - cos (t/2) ≤ cos (t/2) - cos t := by
  have p : 0 ≤ cos (t/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [lo,hi],by linarith only [hi]⟩
  have q := mul_nonneg p (sub_nonneg.mpr (Real.cos_le_one (t/2)))
  have e := Real.cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at e
  linarith only [q,e]

theorem opposite_exists (force : ∀ x, u.arc x → u.low x ≤ z.k x ^ 2 / 2) :
    ∃ x, u.arc x ∧ u.θ x = π := by
  let good (x : ℝ) := 0 < u.θ x ∧ u.θ x < π ∧ 0 < z.k x
  have seed : ∀ᶠ x in atBot, good x := by
    filter_upwards [u.germ,u.angle.eventually (gt_mem_nhds Real.pi_pos)] with t h ht
    exact ⟨h.1,ht,h.2.1⟩
  obtain ⟨a,ha⟩ := eventually_atBot.mp seed
  obtain ⟨a₀,aπ,-⟩ := ha a le_rfl
  have θc : Continuous u.θ := continuous_iff_continuousAt.mpr fun x => (u.dθ x).continuousAt
  have kc : Continuous z.k := continuous_iff_continuousAt.mpr fun x => (z.dk x).continuousAt
  have upper : cos (u.θ a/2) < 1 := by
    rw [←Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [a₀,aπ]) (by linarith only [a₀])
  let c := Real.sqrt (2*(4/3)*(1-cos (u.θ a/2)))
  have cp : 0 < c := Real.sqrt_pos.mpr (by have := sub_pos.mpr upper; positivity)
  have bound (x : ℝ) (ax : a ≤ x) (hx : u.arc x) :
      u.θ a ≤ u.θ x ∧ u.θ x ≤ π ∧ c ≤ z.k x := by
    obtain ⟨l,r,p⟩ := hx x le_rfl
    have mono : u.θ a ≤ u.θ x := by
      have step := u.exit_growth (c:=0) ax (fun t ht => (hx t ht.2).2.2.le)
      linarith only [step]
    refine ⟨mono,r,Real.sqrt_le_iff.mpr ⟨p.le,?_⟩⟩
    have order : cos (u.θ x/2) ≤ cos (u.θ a/2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [a₀])
        (by linarith only [l,r]) (by linarith only [mono])
    have h := force x hx
    rw [low,u.gc] at h
    linarith only [order,h,exit_cosine l r]
  by_contra missing
  have everywhere (x : ℝ) : good x := by
    by_contra bad
    have ax : a < x := lt_of_not_ge fun h => bad (ha x h)
    have op : IsOpen {t | good t} :=
      (isOpen_lt continuous_const θc).inter
        ((isOpen_lt θc continuous_const).inter (isOpen_lt continuous_const kc))
    obtain ⟨b,hb,hmin⟩ := (isCompact_Icc.inter_right op.isClosed_compl).exists_isMinOn
      (f:=id) ⟨x,right_mem_Icc.mpr ax.le,bad⟩ continuous_id.continuousOn
    have ab : a < b := lt_of_le_of_ne hb.1.1 fun eq => hb.2 (ha b eq.ge)
    have before (t : ℝ) (ht : t < b) : good t := by
      rcases le_total t a with ta|at'
      · exact ha t ta
      by_contra fail
      exact ht.not_ge (hmin ⟨⟨at',ht.le.trans hb.1.2⟩,fail⟩)
    have reached : ∀ t < b, u.arc t := by
      intro t ht y hy
      obtain ⟨p,q,r⟩ := before y (hy.trans_lt ht)
      exact ⟨p,q.le,r⟩
    have closed : IsClosed {t | u.θ a ≤ u.θ t ∧ u.θ t ≤ π ∧ c ≤ z.k t} :=
      (isClosed_le continuous_const θc).inter
        ((isClosed_le θc continuous_const).inter (isClosed_le continuous_const kc))
    have edge : b ∈ closure (Ico a b) := by
      rw [closure_Ico ab.ne]
      exact right_mem_Icc.mpr ab.le
    obtain ⟨θb,bπ,kb⟩ := closure_minimal
      (fun t ht => bound t ht.1 (reached t ht.2)) closed edge
    have hit : u.arc b := by
      intro t ht
      rcases ht.eq_or_lt with e|lt
      · subst t
        exact ⟨a₀.trans_le θb,bπ,cp.trans_le kb⟩
      · exact reached t lt t le_rfl
    have strict : u.θ b < π := lt_of_le_of_ne bπ fun eq => missing ⟨b,hit,eq⟩
    exact hb.2 ⟨a₀.trans_le θb,strict,cp.trans_le kb⟩
  have all_arc (t : ℝ) : u.arc t := fun x _ =>
    ⟨(everywhere x).1,(everywhere x).2.1.le,(everywhere x).2.2⟩
  let y := a + π/c
  have ay : a ≤ y := le_add_of_nonneg_right (by positivity)
  have last := u.exit_growth (c:=c) ay (fun t ht => (bound t ht.1 (all_arc t)).2.2)
  rw [show c*(y-a)=π by unfold y; rw [add_sub_cancel_left,mul_div_cancel₀ _ cp.ne']] at last
  linarith only [last,a₀,(everywhere y).2.1]

end ClosedSimilarity.FrozenStress.Incoming
#print axioms ClosedSimilarity.FrozenStress.Incoming.opposite_exists
