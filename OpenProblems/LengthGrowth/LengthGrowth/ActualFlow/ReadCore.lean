import LengthGrowth.ActualFlow.ReadMoving

/-! The remaining source after the entire change-of-coordinates part
has been estimated. Its only unknown spatial derivatives are of orders
one and two in the quadratic remainder and the endpoint velocity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

theorem sourceBudget.neg {R w η B : ℝ} {f : ℝ → ℝ → ℝ} (h : sourceBudget R w η f B) :
    sourceBudget R w η (-f) B := by
  have he := h.scale (A := 1) (fun _ => -1) (fun _ => by norm_num)
  rw [one_mul] at he
  simp only [neg_one_mul] at he
  exact he

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

def rest (g : Forcing) (t x : ℝ) :=
  let L := lengthAt R a.w t
  let b := S.offset g t
  let v := S.u g t
  let s := stretch L b * x
  linearized a.k (truncated a (L+b) - a.k) s +
    bNonlin a.k (excess a L b v) s + driftEnd a L b v * rate (L+b) 1 (4*s) * (a.k s - 1)

def moving (g : Forcing) := -S.gap g - S.transport g

private theorem rest_algebra (l q n d y : ℝ) :
    l + q + n + d + y = l + n + d - (-q - y) := by ring

theorem split_source (g : Forcing) : S.source g = S.rest g - S.moving g := by
  funext t x
  simp only [source,scaleSource,rest,moving,Pi.sub_apply,Pi.neg_apply,gap,gapAt,
    transport,advection]
  exact rest_algebra _ _ _ _ _

theorem rest_criterion (ha : Matching.Front a)
    (hr : Real.sqrt R * (1/R) ≤ readRadius D a.w η K M N J ρ / 2)
    (h : readSmall R a.w η S.gap) (k : readSmall R a.w η S.transport)
    (hz : sourceBudget R a.w η (S.rest 0) ((1/R)/4))
    (hd : ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
      sourceBudget R a.w η (S.rest g - S.rest j) (‖g-j‖/4)) :
    ∃! g : Forcing, S.solves (1/R) g := by
  have hp := zero_lt_one.trans_le S.domain.long
  have h₀ : ‖(0:Forcing)‖ ≤ 1/R := by rw [norm_zero]; positivity
  refine S.split_criterion ha (by positivity) hr S.rest S.moving S.split_source ?_ ?_ ?_ hz hd
  · intro g hg
    filter_upwards [h.1 g hg,k.1 g hg] with t hu hv using hu.neg.sub hv
  · have hi := h.2.1.neg
    have hj := k.2.1
    rw [show 1/R/8 = 1/R/4/2 by ring] at hi hj
    exact hi.sub_half hj ((h.1 _ h₀).mono fun _ h' => h'.neg) (k.1 _ h₀) (by positivity)
  intro g j hg hj
  have hi := (h.2.2 g j hg hj).neg
  have hk := k.2.2 g j hg hj
  rw [show ‖g-j‖/8 = ‖g-j‖/4/2 by ring] at hi hk
  rw [moving,moving,sub_sub_sub_comm,show -S.gap g - -S.gap j = -(S.gap g - S.gap j) by abel]
  refine hi.sub_half hk ?_ ?_ (by positivity)
  · filter_upwards [h.1 g hg,h.1 j hj] with t hu hv using (hu.sub hv).neg
  · filter_upwards [k.1 g hg,k.1 j hj] with t hu hv using hu.sub hv

theorem rest_limit (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (K M N J ρ F T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      sourceBudget R a.w η (S.rest 0) ((1/R)/4) →
      (∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
        sourceBudget R a.w η (S.rest g - S.rest j) (‖g-j‖/4)) →
      ∃! g : Forcing, S.solves (1/R) g := by
  filter_upwards [small_ball ha hw hD η K M N J ρ F T zero_lt_one,
    gap_small ha hw hD η K M N J ρ F T,transport_small ha hw hD hη K M N J ρ F T]
    with R hr hg ht S
  exact S.rest_criterion ha (hr S).1 (hg S) (ht S)

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.split_source
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.rest_limit
