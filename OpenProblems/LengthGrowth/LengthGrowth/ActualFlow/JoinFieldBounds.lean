import LengthGrowth.ActualFlow.JoinFields

/-! Bounds and complex-linear realizations of the pasted space and time fields. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge

set_option maxHeartbeats 750000

variable {L : ℝ → ℝ} {a w : ℝ} {V : Submodule ℂ Jet}

private theorem contract {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (hb : ‖T‖ ≤ 1) (x : X) :
    ‖T x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using T.le_of_opNorm_le hb x

theorem space_norm (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (p : Time D) (u : Time E) (i : Fin 5) :
    ‖spaceField R b c p u i‖ ≤ 40 * bound * (‖p‖ + ‖u‖) := by
  rw [spaceField,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((b.T i).le_of_opNorm_le (b.bound i) p) ?_)
  rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (contract R.T R.bound _).trans ((c.T i).le_of_opNorm_le (c.bound i) u)

theorem localRate_norm (d : Cuts L a w) (ha : 1 ≤ a) (p : Time V) (q : Time H) :
    ‖localRate d p q‖ ≤ |w| * bound * ‖p‖ + ‖q‖ := by
  have h := mul_nonneg (abs_nonneg w) bound_nonneg
  have hb : ‖d.rateOp.T‖ ≤ |w| * bound := d.rateOp.bound.trans (div_le_self h ha)
  rw [localRate]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (d.rateOp.T.le_of_opNorm_le hb _).trans
      (mul_le_mul_of_nonneg_left (contract (slice V 0) (slice_bound V 0) p) h)
  · exact (contract d.win.T d.win.bound _).trans (contract restrictTime restrictTime_bound q)

theorem time_norm (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain)
    (ha : 1 ≤ a) (p : Time D) (q : Time H) (u : Time E) (v : Time H) :
    ‖timeField R d c p q u v‖ ≤ ‖q‖ + ‖v‖ + 41 * |w| * bound * (‖p‖ + ‖u‖) := by
  have hs : ‖(w:ℂ) • c.T 1 u‖ ≤ |w| * (40 * bound * ‖u‖) := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((c.T 1).le_of_opNorm_le (c.bound 1) u) (abs_nonneg _)
  rw [timeField]
  refine (norm_add_le _ _).trans ((add_le_add (localRate_norm d ha p q)
    ((contract R.T R.bound _).trans ((norm_add_le _ _).trans
      (add_le_add (localRate_norm d ha u v) hs)))).trans ?_)
  linarith only [mul_nonneg (mul_nonneg (abs_nonneg w) bound_nonneg) (norm_nonneg p)]

def spaceCLM (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (i : Fin 5) : (Time D × Time E) →L[ℂ] Forcing :=
  (b.T i).coprod ((-1:ℂ)^i.val • R.T.comp (c.T i))

theorem spaceCLM_apply (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (p : Time D) (u : Time E) (i : Fin 5) :
    spaceCLM R b c i (p,u) = spaceField R b c p u i := rfl

def localRateCLM (V : Submodule ℂ Jet) (d : Cuts L a w) :
    (Time V × Time H) →L[ℂ] Forcing :=
  (d.rateOp.T.comp (slice V 0)).coprod (d.win.T.comp restrictTime)

def timeCLM (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain) :
    ((Time D × Time H) × (Time E × Time H)) →L[ℂ] Forcing :=
  (localRateCLM domain d).coprod (R.T.comp (localRateCLM evenDomain d +
    (w:ℂ) • (c.T 1).comp (ContinuousLinearMap.fst ℂ (Time E) (Time H))))

theorem timeCLM_apply (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) :
    timeCLM R d c ((p,q),(u,v)) = timeField R d c p q u v := rfl

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.space_norm
#print axioms LengthGrowth.RotatingFront.Rows.Join.time_norm
#print axioms LengthGrowth.RotatingFront.Rows.Join.spaceCLM_apply
#print axioms LengthGrowth.RotatingFront.Rows.Join.timeCLM_apply
