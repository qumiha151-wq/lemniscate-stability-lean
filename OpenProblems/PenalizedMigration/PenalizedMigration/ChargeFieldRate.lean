import PenalizedMigration.ChargeFieldSpace

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Parametric LengthGrowth.RotatingFront.Rows.Join
variable {h : ℝ} {n : ℕ} {F G V : Family} {Z : ℝ → ℝ → ℝ}

theorem along_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → ℝ → E} {t v : ℝ} {l : ℝ → ℝ} {b : E}
    (p : DifferentiableAt ℝ (Function.uncurry Y) (t,l t))
    (q : HasDerivAt (fun u => Y u (l t)) b t) (d : HasDerivAt l v t) :
    HasDerivAt (fun u => Y u (l u)) (b + v • deriv (Y t) (l t)) t := by
  let D := fderiv ℝ (Function.uncurry Y) (t,l t)
  have r : HasFDerivAt (Function.uncurry Y) D (t,l t) := p.hasFDerivAt
  have r₁ := r.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (l t)))
  have r₂ := r.comp_hasDerivAt (l t) ((hasDerivAt_const (l t) t).prodMk (hasDerivAt_id (l t)))
  have a : b = D (1,0) := q.unique r₁
  have j : deriv (Y t) (l t) = D (0,1) := r₂.deriv
  have sum : ((1:ℝ),v) = ((1:ℝ),(0:ℝ)) + v • (0,1) := by ext <;> simp
  apply (r.comp_hasDerivAt t ((hasDerivAt_id t).prodMk d)).congr_deriv
  rw [a,j,sum,map_add,map_smul]

private theorem through (p : Jets h (n+1) F) {t : ℝ} (ht : t∈Ioo 0 h) (x : ℝ) :
    DifferentiableAt ℝ (Function.uncurry (fun u y => F (0,y) u)) (t,x) := by
  let e : ℝ × ℝ → Plane × ℝ := fun z => ((0,z.2),z.1)
  have de : ContDiff ℝ ∞ e := (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  have m : e (t,x) ∈ (univ : Set Plane) ×ˢ Ioo 0 h := ⟨mem_univ _,ht⟩
  exact ((p.joint.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds m)).differentiableAt (by simp)).comp
    (t,x) (de.differentiable (by simp) _)

theorem carried_jets (hh : 0 ≤ h) (v : ∀ i, Jets h i V)
    (z : OdeTrace (clip hh V) Z) (p : Jets h n F) :
    Jets h n (carried F Z) := by
  have a : AllSpace Z := z.space (clip_space hh (v 0).regular)
  induction n generalizing F with
  | zero => exact carried_regular hh p.regular a
  | succ n ih =>
    have d := p.down
    have q (s : ℝ) (hs : s∈Ioo 0 h) := through p hs
    obtain ⟨r,G,g,k⟩ := p
    refine ⟨carried_regular hh r a,_,?_,ih (k.add ((v n).mul (d.jetX 1)))⟩
    intro u t ht
    have b : HasDerivAt (fun s => Z s u.2) (V (0,Z t u.2) t) t := by
      simpa only [clip,projIcc_of_mem hh (Ioo_subset_Icc_self ht)] using z.rate t u.2
    have w := along_rate (Y:=fun s x => F (0,x) s) (l:=fun s => Z s u.2)
      (q t ht (Z t u.2)) (g (0,Z t u.2) t ht) b
    simp only [carried,jetX,iteratedDeriv_one,smul_eq_mul] at w ⊢
    exact w

theorem smooth_labels (hh : 0 ≤ h) (v : ∀ i, Jets h i V)
    (z : OdeTrace (clip hh V) Z) :
    ContDiffOn ℝ ∞ (Function.uncurry Z) (Ioo 0 h ×ˢ (univ:Set ℝ)) := by
  have pv (j : ℕ) : Jets h j (omitFirst Z) :=
    carried_jets hh v z (Jets.frozen (H:=h) (f:=fun u => u.2) contDiff_snd j)
  have e : ContDiff ℝ ∞ (fun u : ℝ × ℝ => (((0,u.2):Plane),u.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  exact (joint_smooth pv).comp e.contDiffOn (fun _ hu => ⟨mem_univ _,hu.1⟩)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.along_rate
#print axioms MigrationGeometry.RestartDuhamel.Charge.carried_jets
#print axioms MigrationGeometry.RestartDuhamel.Charge.smooth_labels
