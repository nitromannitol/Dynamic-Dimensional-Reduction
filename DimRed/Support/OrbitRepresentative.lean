module

public import DimRed.Support.SandpileFromOdo

@[expose] public section

/-!
# The representative of a cube symmetry orbit

The sorted fundamental domain intersects the orbit of each cube site at one point.
-/

namespace DimRed

open LatticeProb

private theorem foldPointN_apply_eq_max (d N : ℕ) (x : Site d) (i : Fin d) :
    foldPointN d N x i = max (x i) (loCoord N + hiCoord N - x i) := by
  have hl : N / 2 ≤ (N + 1) / 2 := by omega
  have hu : (N + 1) / 2 ≤ N / 2 + 1 := by omega
  have hl' : ((N / 2 : ℕ) : ℤ) ≤ (((N + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast hl
  have hu' : (((N + 1) / 2 : ℕ) : ℤ) ≤ ((N / 2 : ℕ) : ℤ) + 1 := by
    exact_mod_cast hu
  have hs : 1 ≤ loCoord N + hiCoord N ∧ loCoord N + hiCoord N ≤ 2 := by
    simp only [loCoord, hiCoord, sideHalf]
    omega
  by_cases h : 1 ≤ x i
  · have hle : loCoord N + hiCoord N - x i ≤ x i := by omega
    simp [foldPointN, cubeSym, h, max_eq_left hle]
  · have hle : x i ≤ loCoord N + hiCoord N - x i := by omega
    simp [foldPointN, cubeSym, h, max_eq_right hle]

private theorem foldPointN_cubeSym (d N : ℕ) (π : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (x : Site d) :
    foldPointN d N (cubeSym d N π ε x) = foldPointN d N x ∘ π := by
  funext i
  simp only [Function.comp_apply, foldPointN_apply_eq_max, cubeSym]
  cases ε i <;> simp [max_comm]

/-- The representative map is constant on every cube symmetry orbit. -/
theorem toSimplexPointN_cubeSym (d N : ℕ) (π : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (x : Site d) :
    toSimplexPointN d N (cubeSym d N π ε x) = toSimplexPointN d N x := by
  let f : Fin d → ℤ := fun i => -foldPointN d N x i
  have hsort := Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := π)
  funext i
  apply neg_injective
  simpa only [toSimplexPointN, foldPointN_cubeSym, Function.comp_def, f] using congrFun hsort i

/-- The representative map fixes the sorted fundamental domain pointwise. -/
theorem toSimplexPointN_eq_self (d N : ℕ) {x : Site d} (hx : inSimplex d (sideHalf N) x) :
    toSimplexPointN d N x = x := by
  have hfold : foldPointN d N x = x := by
    funext i
    simp [foldPointN, cubeSym, (hx.1 i).1]
  have hsort : Tuple.sort (fun i : Fin d => -x i) = Equiv.refl (Fin d) :=
    Tuple.sort_eq_refl_iff_monotone.mpr fun i j hij => neg_le_neg (hx.2 i j hij)
  unfold toSimplexPointN
  rw [hfold, hsort]
  rfl

/-- The orbit of a cube site contains exactly one point of the sorted fundamental domain. -/
theorem existsUnique_cubeSym_inSimplex (d N : ℕ) {x : Site d} (hx : inCube d N x) :
    ∃! y : Site d, inSimplex d (sideHalf N) y ∧
      ∃ (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool), cubeSym d N π ε x = y := by
  let π := Tuple.sort (fun i : Fin d => -foldPointN d N x i)
  refine ⟨toSimplexPointN d N x, ⟨inSimplex_toSimplexPointN d N x hx, π,
    fun i => decide (1 ≤ x (π i)), ?_⟩, ?_⟩
  · funext i
    rfl
  · rintro y ⟨hy, σ, ε, rfl⟩
    exact (toSimplexPointN_eq_self d N hy).symm.trans (toSimplexPointN_cubeSym d N σ ε x)

end DimRed
