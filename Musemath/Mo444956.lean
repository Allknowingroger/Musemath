import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finite.Defs

/-!
# Left to Solve problem mo-444956

Confusion about Turaev's description of G-bundles on the cylinder and
pairs of pants: https://mathoverflow.net/questions/444956
Problem page: https://lefttosolve.com/p/mo-444956

We use the marked fundamental groupoid model of maps to a K(G,1): the
marked annular groupoid has objects the two ends and arrows i → j
classified by their integer winding. A functor to the one-object
groupoid BG is the arrow map below. Multiplication is in traversal
order.

Status note (2026-12-07): Step 0 checking found this exact target was
already proved on upstream `lefttosolve2/open-math-agents` main
(`proofs/mo-444956.lean`), with an open shorter-proof pull request
(#209685). This file is therefore a verified local proof for the
Musemath repository, not a claim to a new upstream solution, and no
upstream pull request has been opened from it.
-/

namespace Musemath.Mo444956

/-- A marked map: the arrow map of a functor from the marked annular
groupoid to the one-object groupoid of `G`. -/
structure MarkedMap (G : Type*) [Group G] where
  mon : Bool → Bool → ℤ → G
  id_mon : ∀ i, mon i i 0 = 1
  comp_mon : ∀ i j k m n, mon i k (m + n) = mon i j m * mon j k n

/-- The frame at an endpoint: the identity at `false`, and the chosen
zero-winding arrow `false → true` at `true`. -/
private def frame {G : Type*} [Group G] (b : G) : Bool → G
  | false => 1
  | true => b

/-- Normal form: every arrow is determined by the winding-one loop at
`false` and the zero-winding arrow `false → true`. -/
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G)
    (i j : Bool) (n : ℤ) :
    F.mon i j n =
      (frame (F.mon false true 0) i)⁻¹ * F.mon false false 1 ^ n *
        frame (F.mon false true 0) j := by
  have hpow : ∀ n : ℤ, F.mon false false n = F.mon false false 1 ^ n := by
    intro n
    let f : Multiplicative ℤ →* G :=
      { toFun := fun x => F.mon false false x.toAdd
        map_one' := F.id_mon false
        map_mul' := fun x y =>
          F.comp_mon false false false x.toAdd y.toAdd }
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have hframe : ∀ t : Bool,
      F.mon false t 0 = frame (F.mon false true 0) t := by
    intro t
    cases t <;> simp [frame, F.id_mon]
  have h₁ := F.comp_mon false i j 0 n
  have h₂ := F.comp_mon false false j n 0
  rw [zero_add, hframe i] at h₁
  rw [add_zero, hpow n, hframe j] at h₂
  calc F.mon i j n
      = (frame (F.mon false true 0) i)⁻¹ *
          (frame (F.mon false true 0) i * F.mon i j n) := by simp
    _ = (frame (F.mon false true 0) i)⁻¹ * F.mon false false 1 ^ n *
          frame (F.mon false true 0) j := by
        rw [← h₁, h₂, mul_assoc]

/-- The exact Left to Solve target for mo-444956: a marked map is
determined by, and can realise, the pair consisting of the winding-one
loop at `false` and the zero-winding arrow `false → true`; and the
loop at `true` is conjugate to the loop at `false`. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G],
    Function.Bijective (fun F : MarkedMap G =>
      (F.mon false false 1, F.mon false true 0)) ∧
    ∀ F : MarkedMap G,
      F.mon true true 1 =
        (F.mon false true 0)⁻¹ * F.mon false false 1 *
          F.mon false true 0 := by
  intro G _ _
  constructor
  · constructor
    · intro F H h
      have ha : F.mon false false 1 = H.mon false false 1 :=
        congrArg Prod.fst h
      have hb : F.mon false true 0 = H.mon false true 0 :=
        congrArg Prod.snd h
      have hm : F.mon = H.mon := by
        funext i j n
        rw [normalForm F i j n, normalForm H i j n, ha, hb]
      cases F
      cases H
      congr
    · rintro ⟨a, b⟩
      refine ⟨⟨fun i j n => (frame b i)⁻¹ * a ^ n * frame b j,
        by simp [frame], ?_⟩, ?_⟩
      · intro i j k m n
        simp [zpow_add, mul_assoc]
      · simp [frame]
  · intro F
    simpa [frame] using normalForm F true true 1

end Musemath.Mo444956
