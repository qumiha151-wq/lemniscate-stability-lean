import Migration.Carrier.Collar.PeriodicBorel

/-! # Smooth extension through the initial time of a periodic evolution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}

theorem Spatial.joint (s : Spatial X) : Continuous (Function.uncurry X) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have l : z.1-1 ≤ z.1+1 := by linarith
  let q := projIcc _ _ l
  have c : Continuous q := continuous_projIcc
  have b := (s _ _ 0).cont.comp ((c.comp continuous_fst).prodMk continuous_snd)
  apply b.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (Icc_mem_nhds (sub_one_lt z.1) (lt_add_one z.1))] with y hy
  change X y.1 y.2 = X (projIcc _ _ l y.1).val y.2
  rw [projIcc_of_mem l hy]

theorem Spatial.time (s : Spatial X) (x : ℝ) : Continuous (fun t => X t x) :=
  s.joint.comp (continuous_id'.prodMk continuous_const)

def stitch (X Y : ℝ → ℝ → E) (t : ℝ) := if 0 ≤ t then X t else Y t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem stitch_right (i : 0 ≤ t) : stitch X Y t = X t := if_pos i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem stitch_left (e : X 0 = Y 0) (i : t ≤ 0) : stitch X Y t = Y t := by
  rcases i.eq_or_lt with rfl|j
  · rw [stitch_right le_rfl,e]
  · exact if_neg j.not_ge

theorem Spatial.stitching (s : Spatial X) (v : Spatial Y) (e : X 0 = Y 0) :
    Spatial (stitch X Y) := by
  intro a b j
  refine ⟨?_,fun k hk => ?_⟩
  · intro t it
    unfold stitch
    split
    · exact (s a b j).slices t it
    · exact (v a b j).slices t it
  let f := family a b (fun t => iteratedDeriv k (X t))
  let g := family a b (fun t => iteratedDeriv k (Y t))
  have c : Continuous f := (s a b j).joint k hk
  have d : Continuous g := (v a b j).joint k hk
  apply (c.if_le d (continuous_const (y:=(0:ℝ))) (continuous_subtype_val.comp continuous_fst) ?_).congr
  · intro z
    change (if 0 ≤ z.1.val then f z else g z) = iteratedDeriv k (stitch X Y z.1.val) z.2
    by_cases i : 0 ≤ z.1.val
    · rw [if_pos i,stitch_right i]; rfl
    · rw [if_neg i,stitch,if_neg i]; rfl
  intro z hz
  change (0:ℝ) = z.1.val at hz
  simp only [f,g,family,←hz,e]

end

/-! ## Right derivative traces and a two-sided time derivative -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}

def Rate (h : ℝ) (X Y : ℝ → ℝ → E) :=
  ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun s => X s x) (Y t x) t

structure Tower (h : ℝ) (W : ℕ → ℝ → ℝ → E) : Prop where
  spatial : ∀ n, Spatial (W n)
  next : ∀ n, Rate h (W n) (W (n+1))

theorem Rate.cycle (d : Rate h X Y) (p : ∀ t ∈ Ioo 0 h, Function.Periodic (X t) P)
    (i : t ∈ Ioo 0 h) : Function.Periodic (Y t) P := by
  intro x
  apply (d t i (x+P)).unique
  apply (d t i x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds i] with s hs
  exact p s hs x

theorem Tower.trace_cycle (d : Tower h W) (hp : 0 < h)
    (p : ∀ t ∈ Ioo 0 h, Function.Periodic (W 0 t) P) (n : ℕ) :
    Function.Periodic (W n 0) P := by
  have all (k : ℕ) : ∀ t ∈ Ioo 0 h, Function.Periodic (W k t) P := by
    induction k with
    | zero => exact p
    | succ k ih => exact fun _ => (d.next k).cycle ih
  intro x
  have v : EqOn (fun t => W n t (x+P)) (fun t => W n t x) (Ioo 0 h) :=
    fun _ it => all n _ it x
  apply v.closure ((d.spatial n).time _) ((d.spatial n).time _)
  rw [closure_Ioo hp.ne]
  exact ⟨le_rfl,hp.le⟩

variable [CompleteSpace E]

/-- A continuous derivative off zero and a continuous trace determine a
two-sided derivative. Only the fundamental theorem of calculus is used. -/
theorem across_zero {f g : ℝ → E} (cf : Continuous f) (cg : Continuous g)
    (hp : 0 < h) (d : ∀ s < h, s ≠ 0 → HasDerivAt f (g s) s) (i : t < h) :
    HasDerivAt f (g t) t := by
  have w (s : ℝ) (l : s < h) : (∫ u in (0:ℝ)..s, g u) = f s - f 0 := by
    rcases le_total 0 s with m|m
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le m cf.continuousOn
        (fun u k => d u (k.2.trans l) k.1.ne') (cg.intervalIntegrable ..)
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le m cf.continuousOn
          (fun u k => d u (k.2.trans hp) k.2.ne) (cg.intervalIntegrable ..),neg_sub]
  apply ((cg.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (f 0)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds i] with s hs
  rw [w s hs,sub_add_cancel]

end

/-! ## Extension of a periodic right trajectory through time zero -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}
variable [CompleteSpace E]

theorem splice_rate {U V : ℝ → ℝ → E} (hp : 0 < h)
    (cx : Spatial X) (cy : Spatial Y) (cu : Spatial U) (cv : Spatial V)
    (ex : X 0 = U 0) (ey : Y 0 = V 0) (fx : Rate h X Y)
    (fu : ∀ t x, HasDerivAt (fun s => U s x) (V t x) t) (i : t < h) (x : ℝ) :
    HasDerivAt (fun s => stitch X U s x) (stitch Y V t x) t := by
  apply across_zero ((cx.stitching cu ex).time x) ((cy.stitching cv ey).time x) hp _ i
  intro s l m
  rcases lt_or_gt_of_ne m with k|k
  · rw [stitch_left ey k.le]
    apply (fu s x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds k] with u hu
    rw [stitch_left ex (le_of_lt hu)]
  · rw [stitch_right k.le]
    apply (fx s ⟨k,l⟩ x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds k] with u hu
    rw [stitch_right (le_of_lt hu)]

theorem glued_smooth (s : ∀ n, Spatial (W n))
    (d : ∀ n t, t < h → ∀ x, HasDerivAt (fun u => W n u x) (W (n+1) t x) t)
    (i : t < h) (x : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry (W 0)) (t,x) := by
  have k (j n : ℕ) : Rows (t-1) h j (W n) := by
    induction j generalizing n with
    | zero => exact start_rows (fun _ _ _ _ => s n ..)
    | succ j ih => exact (ih n).gain (ih (n+1)) (fun u hu => d n u hu.2)
  exact Rows.finish (fun j => k j 0) ⟨sub_one_lt _,i⟩ x

/-- Preserve a right trajectory on its half-open interval. A smooth periodic
continuation to negative times carries the same right derivatives at zero. -/
theorem Tower.extension (d : Tower h W) (hp : 0 < h) (pp : 0 < P)
    (p : ∀ t ∈ Ico 0 h, Function.Periodic (W 0 t) P) :
    ∃ F : ℝ → ℝ → E, (∀ t, Function.Periodic (F t) P) ∧
      (∀ t ∈ Ico 0 h, F t = W 0 t) ∧
      (∀ t < h, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) ∧
      ∀ t ∈ Ico 0 h, ∀ x, HasDerivAt (fun u => F u x) (W 1 t x) t := by
  obtain ⟨v⟩ := expansion (G:=fun n => W n 0) pp
    (d.trace_cycle hp (fun t i => p t ⟨i.1.le,i.2⟩)) (fun n => (d.spatial n).smooth 0)
  let Z := fun n => stitch (W n) (v.value n 0)
  have eq (n : ℕ) : W n 0 = v.value n 0 0 := (v.matches_at_zero n).symm
  have s (n : ℕ) : Spatial (Z n) := (d.spatial n).stitching (v.spatial n 0) (eq n)
  have f (n : ℕ) (t : ℝ) (i : t < h) (x : ℝ) :
      HasDerivAt (fun u => Z n u x) (Z (n+1) t x) t :=
    splice_rate hp (d.spatial n) (d.spatial (n+1)) (v.spatial n 0) (v.spatial (n+1) 0)
      (eq n) (eq (n+1)) (d.next n) (v.dt n 0) i x
  let F := fun t => if t < h then Z 0 t else W 0 0
  have ok (t : ℝ) (it : t < h) : F t = Z 0 t := if_pos it
  refine ⟨F,?_,fun t it => (ok t it.2).trans (stitch_right it.1),?_,?_⟩
  · intro t
    by_cases i : t < h
    · rw [ok t i]
      rcases le_total 0 t with k|k
      · rw [show Z 0 t = W 0 t from stitch_right k]
        exact p t ⟨k,i⟩
      · rw [show Z 0 t = v.value 0 0 t from stitch_left (eq 0) k]
        exact v.periodic 0 0 t
    · rw [show F t = W 0 0 from if_neg i]
      exact p 0 ⟨le_rfl,hp⟩
  · intro t i x
    apply (glued_smooth s f i x).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds i)] with u hu
    exact congrFun (ok u.1 hu) u.2
  · intro t i x
    rw [show W 1 t = Z 1 t from (stitch_right i.1).symm]
    apply (f 0 t i.2 x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds i.2] with u hu
    exact congrFun (ok u hu) x

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.Spatial.stitching
#print axioms MigrationGeometry.Carrier.Collar.Tower.trace_cycle
#print axioms MigrationGeometry.Carrier.Collar.across_zero
#print axioms MigrationGeometry.Carrier.Collar.Tower.extension
