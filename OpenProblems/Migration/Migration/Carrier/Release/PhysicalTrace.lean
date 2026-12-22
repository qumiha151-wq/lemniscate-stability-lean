import Migration.Carrier.Release.LocalizedHeight

/-! # A common differential calculus for the winding and its frozen cells -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)
variable {F : Room → ℂ} (h : Pattern J δ F)
  {u v : ℝ}

def spaceDir (e : ℝ) : Room := (0,e,1)
def timeDir (e z : ℝ) : Room := ((0,0,z^2,clockFactor*e^2),0,0)

def alongSpace (F : Room → ℂ) (q : Room) :=
  fderiv ℝ F q (spaceDir q.1.1)

def alongTime (F : Room → ℂ) (q : Room) : ℂ :=
  ((2*q.1.2.2.1:ℝ):ℂ) * F q + fderiv ℝ F q (timeDir q.1.1 q.1.2.2.1)

def inFrame (F : Room → ℂ) (q : Room) :=
  alongSpace F q * conj (T q.2.2)

include h

theorem Pattern.spatial : Pattern J δ (alongSpace F) := by
  refine ⟨fun q p => (h.derivative.reg q p).clm_apply ?_,?_,?_⟩
  · exact contDiffAt_const.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_const)
  · intro q
    rw [alongSpace,alongSpace,h.derivative.fast]
    simp [fastPeriod]
  intro q
  rw [alongSpace,alongSpace,h.derivative.slow]
  simp [slowPeriod]

theorem Pattern.temporal : Pattern J δ (alongTime F) := by
  refine ⟨?_,?_,?_⟩
  · intro q p
    have b : ContDiffAt ℝ ∞ (fun q : Room => q.1.2.2.1) q := contDiffAt_fst.snd.snd.fst
    exact ((castC (contDiffAt_const.mul b)).mul (h.reg q p)).add
      ((h.derivative.reg q p).clm_apply
        ((contDiffAt_const.prodMk (contDiffAt_const.prodMk
          ((b.pow 2).prodMk (contDiffAt_const.mul (contDiffAt_fst.fst.pow 2))))).prodMk
            (contDiffAt_const.prodMk contDiffAt_const)))
  · intro q
    rw [alongTime,alongTime,h.fast,h.derivative.fast]
    simp [fastPeriod]
  intro q
  rw [alongTime,alongTime,h.slow,h.derivative.slow]
  simp [slowPeriod]

theorem Pattern.frame : Pattern J δ (inFrame F) := by
  refine ⟨fun q p => (h.spatial.reg q p).mul (bar
    (T_smooth.contDiffAt.comp q contDiffAt_snd.snd)),?_,?_⟩
  · intro q
    rw [inFrame,inFrame,h.spatial.fast]
    simp [fastPeriod,T_period q.2.2]
  intro q
  rw [inFrame,inFrame,h.spatial.slow]
  simp [slowPeriod]

theorem Pattern.repeat_space (n : ℕ) : Pattern J δ (alongSpace^[n] F) := by
  induction n with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.spatial

end

/-! ## One chain rule for both the physical winding and a frozen slow phase -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)
variable {F : Room → ℂ} (h : Pattern J δ F)
  {u v : ℝ}

variable (s : |r| ≤ 1/4) (a : e ∈ Icc (-δ) δ) (b : u + slowTime e t ∈ J) (l : t ≤ 0)

def site (u v e r t x : ℝ) : Room :=
  ((e,r,window t,u + slowTime e t),v + e*x,x)
def scan (u v e r : ℝ) (F : Room → ℂ) (t x : ℝ) :=
  coeffTime r t * F (site u v e r t x)

theorem physical_scan (e r : ℝ) (F : Room → ℂ) : scan 0 0 e r F = trace e r F := by
  funext t x
  simp [trace,node,scan,site]

theorem site_x (u v e r t x : ℝ) :
    HasDerivAt (site u v e r t) (spaceDir e) x := by
  have d : HasDerivAt (fun x => v+e*x) e x :=
    (((hasDerivAt_id' x).const_mul e).const_add v).congr_deriv (mul_one _)
  exact (hasDerivAt_const x _).prodMk (d.prodMk (hasDerivAt_id' x))

include l

theorem site_t (u v e r x : ℝ) :
    HasDerivAt (fun t => site u v e r t x) (timeDir e (window t)) t := by
  have d : HasDerivAt (fun t => u+slowTime e t) (clockFactor*e^2) t :=
    (((hasDerivAt_id' t).const_mul (clockFactor*e^2)).const_add u).congr_deriv (mul_one _)
  exact ((hasDerivAt_const t e).prodMk ((hasDerivAt_const t r).prodMk
    ((window_d l).prodMk d))).prodMk ((hasDerivAt_const t (v+e*x)).prodMk (hasDerivAt_const t x))

theorem coeffTime_d (r : ℝ) :
    HasDerivAt (coeffTime r) (coeffTime r t * ((2*window t:ℝ):ℂ)) t := by
  apply ((((window_d l).fun_pow 2).const_mul (r^2)).ofReal_comp).congr_deriv
  unfold coeffTime
  norm_num
  ring

include s a b
theorem site_in (v x : ℝ) : (site u v e r t x).1 ∈ block J δ :=
  ⟨a,abs_le.mp s,⟨(window_pos l).le,window_le l⟩,b⟩

include h

theorem scan_x (v x : ℝ) :
    HasDerivAt (scan u v e r F t) (scan u v e r (alongSpace F) t x) x :=
  (((h.reg _ (site_in s a b l v x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (site_x u v e r t x)).const_mul _

theorem scan_t (v x : ℝ) :
    HasDerivAt (fun τ => scan u v e r F τ x) (scan u v e r (alongTime F) t x) t := by
  have g := ((h.reg _ (site_in s a b l v x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (site_t l u v e r x)
  apply ((coeffTime_d l r).mul g).congr_deriv
  simp only [Function.comp_apply,scan,alongTime,site]
  ring

end

/-! ## The actual frame and its derivatives retain one common scalar factor -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)
variable {F : Room → ℂ} (h : Pattern J δ F)
  {u v : ℝ}

variable (s : |r| ≤ 1/4) (a : e ∈ Icc (-δ) δ) (b : u + slowTime e t ∈ J) (l : t ≤ 0)

def jetFields (F : Room → ℂ) (q : Room) : Fields :=
  let G := inFrame F
  (G q,alongSpace G q,alongSpace (alongSpace G) q,
    alongSpace (alongSpace (alongSpace G)) q,alongTime F q)

theorem Pattern.prod {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Room → E} {g : Room → G}
    (p : Pattern J δ f) (q : Pattern J δ g) : Pattern J δ (fun x => (f x,g x)) :=
  ⟨fun y t => (p.reg y t).prodMk (q.reg y t),
    fun x => Prod.ext (p.fast x) (q.fast x),fun x => Prod.ext (p.slow x) (q.slow x)⟩

include h in
theorem Pattern.fields : Pattern J δ (jetFields F) :=
  h.frame.prod (h.frame.spatial.prod (h.frame.spatial.spatial.prod
    (h.frame.spatial.spatial.spatial.prod h.temporal)))

include h s a b l

theorem scan_deriv (v : ℝ) :
    deriv (scan u v e r F t) = scan u v e r (alongSpace F) t :=
  funext fun x => (scan_x h s a b l v x).deriv

theorem scan_all (v : ℝ) (m : ℕ) :
    iteratedDeriv m (scan u v e r F t) = scan u v e r (alongSpace^[m] F) t := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ m ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply',
      scan_deriv (h.repeat_space m) s a b l]

theorem scan_frame (v : ℝ) :
    frame (scan u v e r F t) = scan u v e r (inFrame F) t := by
  funext x
  rw [frame,scan_deriv h s a b l]
  simp only [scan,inFrame,mul_assoc,site]

theorem scan_fields (v x : ℝ) :
    fields (scan u v e r F) t x = coeffTime r t • jetFields F (site u v e r t x) := by
  rw [fields,scan_frame h s a b l]
  simp only [scan_deriv h.frame s a b l v,scan_deriv h.frame.spatial s a b l v,
    scan_deriv h.frame.spatial.spatial s a b l v,dt,(scan_t h s a b l v x).deriv]
  rfl

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.Pattern.temporal
#print axioms MigrationGeometry.Carrier.Release.Pattern.frame
#print axioms MigrationGeometry.Carrier.Release.scan_x
#print axioms MigrationGeometry.Carrier.Release.scan_t
#print axioms MigrationGeometry.Carrier.Release.scan_all
#print axioms MigrationGeometry.Carrier.Release.scan_fields
