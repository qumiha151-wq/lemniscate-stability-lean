import Migration.FourierMatrixChecker

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

def bucketStrip (bits K : ℕ) (s : Spec) (l : List Raw) : ℤ×ℤ :=
  l.foldr (fun a z=>add (stripTerm bits K s a) z) (0,0)

theorem strip_filtered (bits K j : ℕ) (s : Spec) (l : List Raw) :
    strip bits K j s l=bucketStrip bits K s (l.filter (fun a=>a.time==j)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold strip at ih ⊢
    unfold bucketStrip at ih ⊢
    by_cases h : a.time=j <;> simp [h,ih]

/-- The bucket at index j contains exactly the original coefficients at time j. -/
def indexedTimes : ℕ → List (List Raw) → Bool
  | _,[] => true
  | i,l::ls => l.all (fun a=>a.time==i) && indexedTimes (i+1) ls

private theorem before_buckets (j i : ℕ) (b : List (List Raw)) (earlier : j < i)
    (ok : indexedTimes i b=true) : b.flatten.filter (fun a=>a.time==j)=[] := by
  induction b generalizing i with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp ok
    have none : l.filter (fun a=>a.time==j)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have eq:=List.all_eq_true.mp h a ha
      simp only [beq_iff_eq] at eq
      simp [eq,Nat.ne_of_gt earlier]
    rw [List.flatten_cons,List.filter_append,none,List.nil_append]
    exact ih _ (by omega) t

private theorem select_bucket (n i : ℕ) (b : List (List Raw)) (ok : indexedTimes i b=true) :
    b.flatten.filter (fun a=>a.time==i+n)=(b[n]?).getD [] := by
  induction b generalizing i n with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp ok
    cases n with
    | zero =>
      simp only [Nat.add_zero,List.flatten_cons,List.filter_append,List.getElem?_cons_zero,Option.getD_some]
      rw [before_buckets i (i+1) ls (by omega) t,List.append_nil]
      exact List.filter_eq_self.mpr (List.all_eq_true.mp h)
    | succ n =>
      have none : l.filter (fun a=>a.time==i+(n+1))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        have eq:=List.all_eq_true.mp h a ha
        simp only [beq_iff_eq] at eq
        simp [eq]
      rw [List.flatten_cons,List.filter_append,none,List.nil_append,List.getElem?_cons_succ,
        show i+(n+1)=i+1+n by omega]
      exact ih n (i+1) t

theorem strip_from_buckets (bits K j : ℕ) (s : Spec) (raw : List Raw) (b : List (List Raw))
    (same : raw=b.flatten) (ok : indexedTimes 0 b=true) :
    strip bits K j s raw=bucketStrip bits K s ((b[j]?).getD []) := by
  rw [strip_filtered,same]
  congr 1
  simpa only [Nat.zero_add] using select_bucket j 0 b ok

def packBuckets (bits S T K : ℕ) (s : Spec) (b : List (List Raw)) : ℤ×ℤ :=
  (List.range (T+1)).foldr (fun j z=>add
    (temporal bits S T j (bucketStrip bits K s ((b[j]?).getD []))) z) (0,0)

theorem fieldPack_from_buckets (bits S T K : ℕ) (s : Spec) (raw : List Raw) (b : List (List Raw))
    (same : raw=b.flatten) (ok : indexedTimes 0 b=true) :
    fieldPack bits S T K s raw=packBuckets bits S T K s b := by
  unfold fieldPack packBuckets
  simp only [strip_from_buckets bits K _ s raw b same ok]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.strip_from_buckets
