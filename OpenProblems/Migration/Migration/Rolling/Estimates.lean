import Migration.Rolling.Bridge
import Migration.Rolling.Record

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

variable (b : Slab)

theorem qAt_eq (i : Fin (b.m-1)) :
    (compute b).qAt i = qrow (b.tail i) b.n := by
  simp only [Plan.qAt,compute]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem_ofFn]
  rfl

theorem auxAt_eq (i : Fin (b.m+1)) (f : ℕ → ℕ) :
    auxAt (List.ofFn (fun j : Fin (b.m+1) => auxrow (f j) b.n)) i =
      auxrow (f i) b.n := by
  rw [auxAt,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem_ofFn]
  rfl

theorem from_angle (j : ℕ) (f : QRow → Pair)
    (h : ∀ e n, f (qrow e n) = item e n j) :
    theta b.n b.m f (compute b) = angle b j := by
  unfold theta angle
  simp only [qAt_eq,h]
  have l : (compute b).left = qrow b.l b.n := rfl
  have r : (compute b).right = qrow b.r b.n := rfl
  rw [l,r,h,h]

theorem from_lines (f : ℕ → ℕ) (j : ℕ) (g : AuxRow → Pair)
    (h : ∀ x n, g (auxrow x n) = row (field n x j) (n+1) (n+1) 0) :
    lines b.n b.m g (List.ofFn (fun i : Fin (b.m+1) => auxrow (f i) b.n)) =
    even b f j := by
  simp only [lines,even,auxAt_eq,h]

theorem from_rate : rateOf b.n b.m (compute b) = speed b := by
  simp only [rateOf,speed,qAt_eq]
  rfl

theorem Plan.to_flat (h : (compute b).flat = true) : b.flat = true := by
  rw [Plan.flat,List.all_eq_true] at h
  rw [Slab.flat,Fast.all_iff]
  intro i
  exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.from_angle
#print axioms Migration.Rolling.Numeric.from_lines
#print axioms Migration.Rolling.Numeric.from_rate
#print axioms Migration.Rolling.Numeric.Plan.to_flat

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

def Description.limits (d : Description) : Band.Limits := ⟨d.j,d.h,d.z⟩

def Description.errors (d : Description) := d.limits.errors 703 d.n

variable {d : Description} {q f p : ℕ → ℕ} {t : Trace}

theorem Description.checks
    (h : (d.withData q f p).Shape)
    (ok : d.check (compute (d.withData q f p)) t) :
    (d.withData q f p).piece.Checks d.errors := by
  let b := d.withData q f p
  have a (j : ℕ) (r : QRow → Pair)
      (e : ∀ o n, r (qrow o n) = item o n j) :
      theta d.n d.m r (compute (d.withData q f p)) = angle b j :=
    from_angle b j r e
  have l (j : ℕ) (r : AuxRow → Pair)
      (e : ∀ x n, r (auxrow x n) = row (field n x j) (n+1) (n+1) 0) :
      lines d.n d.m r (compute (d.withData q f p)).b = even b b.b j :=
    from_lines b b.b j r e
  have r (j : ℕ) (s : AuxRow → Pair)
      (e : ∀ x n, s (auxrow x n) = row (field n x j) (n+1) (n+1) 0) :
      lines d.n d.m s (compute (d.withData q f p)).p = even b b.p j :=
    from_lines b b.p j s e
  have k : rateOf d.n d.m (compute (d.withData q f p)) = speed b := from_rate b
  unfold check at ok
  dsimp only at ok
  obtain ⟨_,flat,x,y,z⟩ := ok
  refine Slab.checks (l:=d.limits) h (Plan.to_flat _ flat) ?_ ?_ ?_
  · rw [← sq_cast]
    rw [a 1 QRow.one (fun _ _ => rfl),l 0 AuxRow.plain (fun _ _ => rfl)] at x
    exact x
  · rw [← stress_cast]
    rw [a 2 QRow.two (fun _ _ => rfl),l 0 AuxRow.plain (fun _ _ => rfl),
      r 1 AuxRow.slope (fun _ _ => rfl)] at y
    exact y
  · rw [← force_cast]
    rw [a 1 QRow.one (fun _ _ => rfl),a 4 QRow.four (fun _ _ => rfl),
      r 0 AuxRow.plain (fun _ _ => rfl),l 1 AuxRow.slope (fun _ _ => rfl),k] at z
    exact z


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Description.checks

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

def Detail.atZero (y : Detail) (j : ℕ) : ℤ :=
  match j with
  | 0 => y.a
  | 1 => y.b
  | 2 => y.c
  | _ => y.d

def Detail.mass (y : Detail) (j : ℕ) : ℕ :=
  if j = 1 then y.one else y.three

def Detail.root (y : Detail) := (2*y.energy).sqrt + 1

variable {e : End} {n j : ℕ} {s : Slab} {t : Trace}

theorem readZero (h : Ready width e.top bias) (hj : j ≤ 4) :
    (e.ord j).zero width = Time.zeroRow (jet e.table j) := by
  rw [End.ord,h.pack _ le_rfl hj,End.table,Wave.jet_data,(h.good _ le_rfl hj).zero]

theorem readMass (h : Ready width e.top bias) (hj : j ≤ 4) :
    (e.ord j).total width e.top = (jet e.table j).mass := by
  rw [End.ord,h.pack _ le_rfl hj,End.table,Wave.jet_data,(h.good _ le_rfl hj).total]

theorem Detail.atZero_eq (h : Ready width e.top bias) (hj : j ≤ 3) :
    (detail e).atZero j = Time.zeroRow (jet e.table j) := by
  rw [← readZero h (by omega)]
  interval_cases j <;> rfl

theorem Detail.mass_eq (h : Ready width e.top bias) (hj : j = 1 ∨ j = 3) :
    (detail e).mass j = (jet e.table j).mass := by
  rw [← readMass h (by omega)]
  rcases hj with rfl|rfl <;> rfl

theorem Detail.root_eq (h : Ready width e.top bias) :
    (detail e).root = Mass.charge (jet e.table 2) := by
  have k : 2 ≤ 4 := by decide
  simp only [root,detail,End.ord,h.pack _ le_rfl k,End.table,Wave.jet_data,
    (h.good _ le_rfl k).energy,Mass.charge]

def Trace.row (a : Trace) (i : ℕ) := a.q[i]?.getD default
def Trace.even {m : ℕ} (a : Trace) : Time.Coeff m :=
  fun i => a.p[i.val]?.getD 0

theorem Trace.row_eq (u : (compute s).report = t) (i : ℕ) (hi : i < s.m-1) :
    t.row i = detail (s.tail i) := by
  rw [← u,row,Plan.report]
  simp only [compute,List.map_ofFn]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  rfl

theorem Trace.even_eq (h : s.Shape) (u : (compute s).report = t) :
    t.even = Time.evenSample s.piece := by
  funext i
  rw [← u,even,Plan.report]
  simp only [compute,List.map_ofFn]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
  have g := baseline.mono h.2.2.1
  have e := (g.good (s.p i) (by decide : 0 ≤ 1) (by decide : 0 ≤ 4)).zero
  rw [← g.pack _ (by decide : 0 ≤ 1) (by decide : 0 ≤ 4)] at e
  exact e

theorem ordered (s : Slab) : Mass.accepts s.angleData 2 = true := by
  rw [Mass.accepts]
  simp only [Bool.and_eq_true]
  have t (a : End) : Mass.ordered (jet a.table 2) = true := by
    rw [End.table,Wave.jet_data,Wave.ordered]
  refine ⟨⟨t s.l,t s.r⟩,(Fast.all_iff _).mpr ?_⟩
  intro i
  rw [Slab.get_tail]
  exact t _


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Detail.mass_eq
#print axioms Migration.Rolling.Numeric.Detail.root_eq
#print axioms Migration.Rolling.Numeric.Trace.row_eq
#print axioms Migration.Rolling.Numeric.Trace.even_eq
#print axioms Migration.Rolling.Numeric.ordered

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

def Trace.tail (t : Trace) (m j : ℕ) := ∑ i : Fin (m-1), 8*(t.row i).mass j

def Trace.budget (t : Trace) (m : ℕ) (l r : End) :=
  max (detail l).root (detail r).root + ∑ i : Fin (m-1), 4*(t.row i).root

variable {s : Slab} {t : Trace}

theorem Trace.tail_eq (h : s.Shape) (u : (compute s).report = t)
    {j : ℕ} (hj : j = 1 ∨ j = 3) :
    t.tail s.m j = s.angleData.costTail j := by
  let f (n : ℕ) := ∑ i : Fin n, 8*(t.row i).mass j
  have a : f s.angleData.tail.length = f (s.m-1) := congrArg f s.size
  unfold tail
  rw [← show f s.angleData.tail.length = ∑ i : Fin (s.m-1), 8*(t.row i).mass j from a]
  unfold f Arc.costTail
  apply Finset.sum_congr rfl
  intro i _
  rw [Slab.get_tail,row_eq u i (by rw [← s.size]; exact i.isLt)]
  have k : Ready width (s.tail i).top bias := h.ready
  rw [Detail.mass_eq k hj]

theorem Trace.budget_eq (h : s.Shape) (u : (compute s).report = t) :
    t.budget s.m s.l s.r = Mass.budget s.angleData 2 := by
  let f (n : ℕ) := ∑ i : Fin n, 4*(t.row i).root
  have a : f s.angleData.tail.length = f (s.m-1) := congrArg f s.size
  unfold budget
  rw [Detail.root_eq (h.ready.mono h.1),Detail.root_eq (h.ready.mono h.2.1),
    ← show f s.angleData.tail.length = ∑ i : Fin (s.m-1), 4*(t.row i).root from a]
  unfold f Mass.budget Mass.tail
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Slab.get_tail,row_eq u i (by rw [← s.size]; exact i.isLt)]
  have k : Ready width (s.tail i).top bias := h.ready
  rw [Detail.root_eq k]


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.Trace.budget_eq
#print axioms Migration.Rolling.Numeric.Trace.tail_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

/-- A derivative bound without Fourier norms. Take a symmetric interval
of radius 1/K about x and compare the middle derivative to its mean. -/
theorem local_interpolation {f g h : ℝ → ℝ} {K : ℝ} (k : 0 < K)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (lo : ∀ x, |f x| ≤ K) (hi : ∀ x, |h x| ≤ K^3) (x : ℝ) :
    |g x| ≤ 2*K^2 := by
  let a := x - 1/K
  let b := x + 1/K
  have p : 0 < 1/K := by positivity
  have h₁ : a < b := by unfold a b; linarith
  have c : Continuous f := continuous_iff_continuousAt.mpr fun z => (df z).continuousAt
  obtain ⟨y,⟨hy,hy'⟩,e⟩ := exists_hasDerivAt_eq_slope f g h₁ c.continuousOn (fun z _ => df z)
  have r : |g y| ≤ K^2 := by
    rw [e,abs_div,abs_of_pos (sub_pos.mpr h₁),div_le_iff₀ (sub_pos.mpr h₁)]
    calc
      _ ≤ |f b| + |f a| := abs_sub _ _
      _ ≤ K + K := add_le_add (lo _) (lo _)
      _ = _ := by unfold a b; field_simp;ring
  have t : |g x - g y| ≤ K^3 * |x-y| := by
    simp only [← Real.norm_eq_abs]
    exact (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (dg z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs];exact hi z) (mem_univ _) (mem_univ _)
  have d : |x-y| ≤ 1/K := by
    unfold a at hy
    unfold b at hy'
    rw [abs_le]
    constructor <;> linarith
  calc
    |g x| ≤ |g x - g y| + |g y| := by simpa using abs_add_le (g x - g y) (g y)
    _ ≤ K^3 * (1/K) + K^2 := add_le_add (t.trans (mul_le_mul_of_nonneg_left d (by positivity))) r
    _ = _ := by field_simp;ring


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.local_interpolation

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

/-- A periodic primitive of mean zero is bounded by the diameter of
its image. This estimate does not use a spectral representation. -/
theorem primitive_size {P : ℝ → ℝ} (trialP : Trial P)
    (per : Function.Periodic P period) {H : ℝ} (hn : 0 ≤ H)
    (hp : ∀ x, |deriv P x| ≤ H) (x : ℝ) :
    |P x| ≤ H * period := by
  obtain ⟨a,ha,hx⟩ := per.exists_mem_Ico₀ period_pos x
  have z : (∫ t in (0:ℝ)..period, P t) = 0 := by
    have v := trialP.mean
    rw [AngleRecovery.average,div_eq_zero_iff] at v
    exact v.resolve_right period_pos.ne'
  have b (y : ℝ) (hy : y ∈ Icc 0 period) : ‖P a - P y‖ ≤ H*period := by
    have k : |a - y| ≤ period := abs_le.mpr
      ⟨by linarith [ha.1,hy.2],by linarith [ha.2,hy.1]⟩
    apply le_trans ((convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => trialP.diff t)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hp t) (mem_univ y) (mem_univ a))
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left k hn
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=period) (f:=fun t => P a - P t) (C:=H*period)
    (fun t ht => b t (by rw [uIoc_of_le period_pos.le] at ht;exact Ioc_subset_Icc_self ht))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (trialP.diff.continuous.intervalIntegrable ..),intervalIntegral.integral_const,z,sub_zero,sub_zero,
    smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos period_pos,mul_comm period] at h
  simpa only [hx] using (le_of_mul_le_mul_right h period_pos)


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.primitive_size

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

/-- Subtract the stress balance at a stationary point of P. The
unknown spatial constant then drops out of the estimate. -/
theorem stress_size {g B P : ℝ → ℝ} {M K : ℝ}
    (trialP : Trial P)
    (hg : ∀ x, |g x| ≤ 2*K^2) (hb : ∀ x, |B x| ≤ 2*K^2)
    (r : ∀ x, |g x^2-B x^2/2-M-deriv P x| ≤ K^4) (x : ℝ) :
    |deriv P x| ≤ 8*K^4 := by
  obtain ⟨y,_,e⟩ := exists_hasDerivAt_eq_slope P (deriv P) period_pos
    trialP.diff.continuous.continuousOn (fun z _ => (trialP.diff z).hasDerivAt)
  rw [trialP.edge,sub_self,zero_div] at e
  have h (z : ℝ) : -3*K^4 ≤ M+deriv P z ∧ M+deriv P z ≤ 5*K^4 := by
    obtain ⟨s,t⟩ := abs_le.mp (r z)
    have a := pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
    have b := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    rw [sq_abs] at a b
    constructor
    · linarith only [t,b,sq_nonneg (g z)]
    · linarith only [s,a,sq_nonneg (B z)]
  have hy := h y
  rw [e,add_zero] at hy
  exact abs_le.mpr ⟨by linarith [hy.2,(h x).1],by linarith [hy.1,(h x).2]⟩

theorem drift_size {f g B P : ℝ → ℝ} {M K : ℝ}
    (k : 0 < K) (t : Trial P) (p : Function.Periodic P period)
    (hf : ∀ x, |f x| ≤ K) (hg : ∀ x, |g x| ≤ 2*K^2)
    (u : ∀ x, |f x^2 - B x| ≤ K^2)
    (v : ∀ x, |2*f x*g x - deriv B x| ≤ K^3)
    (w : ∀ x, |g x^2-B x^2/2-M-deriv P x| ≤ K^4) (x : ℝ) :
    |P x - 5/4*deriv B x| ≤ (8*K^4)*period + 25/4*K^3 := by
  have b (z : ℝ) : |B z| ≤ 2*K^2 := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    rw [sq_abs] at a
    have h := abs_le.mp (u z)
    exact abs_le.mpr ⟨by linarith [h.2,sq_nonneg (f z)],by linarith [h.1]⟩
  have c := primitive_size t p (by positivity : 0 ≤ 8*K^4) (stress_size t hg b w) x
  have r : |2*f x*g x| ≤ 4*K^3 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * K * (2*K^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf x) (by norm_num))
          (hg x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have s := abs_le.mp (v x)
  have d : |deriv B x| ≤ 5*K^3 :=
    abs_le.mpr ⟨by linarith [s.2,(abs_le.mp r).1],by linarith [s.1,(abs_le.mp r).2]⟩
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
  exact add_le_add c (by linarith only [d])


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.stress_size
#print axioms Migration.Rolling.Numeric.drift_size

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

open Set MeasureTheory
open scoped ContDiff
open MigrationGeometry
open PhysicalModes GeometricRate Flow ProjectedAngle

variable {n m : ℕ} {u : Piece n m} {e : Errors} {s c δ K : ℝ}

theorem spatial (u : Piece n m) (j : ℕ) (s x : ℝ) :
    HasDerivAt (u.q j s) (u.q (j+1) s x) x := by
  unfold Piece.q Piece.ang
  simp only [Arc.row_eq]
  exact (u.a.drow j s x).div_const _

theorem field_periodic (u : Piece n m) (s : ℝ) :
    Function.Periodic (u.P s) period := by
  intro x
  have h (a : Table) : realRow 0 a (x+period) = realRow 0 a x := by
    have y : Function.Periodic (a.signal 0) period := Table.wave_periodic _ _ _
    simpa only [realRow_zero] using congrArg (fun z : ℂ => 2*z.re) (y x)
  simp only [Piece.P,ProductTest.field,Bigraded.line,h]

structure Relative (e : Errors) (K : ℝ) : Prop where
  j : e.square ≤ K^2
  d : e.slope ≤ K^3
  h : e.stress ≤ K^4

theorem pointwise (ok : u.Checks e) (k : 0 < K) (b : Relative e K)
    (hs : s ∈ Icc 0 1)
    (lo : ∀ x, |u.q 1 s x| ≤ K)
    (hi : ∀ x, |u.q 3 s x| ≤ K^3) (x : ℝ) :
    |u.q 2 s x| ≤ 2*K^2 ∧
    |u.drift s x| ≤ (8*K^4)*period + 25/4*K^3 := by
  have a := local_interpolation k (spatial u 1 s) (spatial u 2 s) lo hi
  exact ⟨a x,drift_size k (ok.fits.primitive s) (field_periodic u s) lo a
    (fun z => (ok.square hs z).trans b.j) (fun z => (ok.slope hs z).trans b.d)
    (fun z => (ok.stress hs z).trans b.h) x⟩

theorem correct (ok : u.Checks e) (b : Relative e 160) (hc : |c| ≤ δ)
    (hd : δ ≤ 1)
    (lo : ∀ s ∈ Icc 0 1, ∀ x, |u.q 1 s x| ≤ 160)
    (hi : ∀ s ∈ Icc 0 1, ∀ x, |u.q 3 s x| ≤ 160^3) :
    u.Shift c δ := by
  refine ⟨hc,hd,.inr ?_⟩
  intro s hs x
  obtain ⟨h,v⟩ := pointwise ok (by norm_num) b hs (lo s hs) (hi s hs) x
  have p : period ≤ 8 := by unfold period;linarith [Real.pi_lt_four]
  exact ⟨(lo s hs x).trans (by norm_num),h.trans (by norm_num),v.trans (by linarith only [p])⟩


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.pointwise
#print axioms Migration.Rolling.Numeric.correct
