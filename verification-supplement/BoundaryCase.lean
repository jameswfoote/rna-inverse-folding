import ClauseBlocks
import Soundness
namespace RNA.BoundaryCase
open RNA.Folding RNA.ClauseBlocks RNA.Soundness
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The three consecutive heights 4,5,6 and tip length 23 violate the margin.
    All sites come from the same variable-length constructor as the positive witness. -/
def word := branchWord .first 3 23 ++ branchWord .second 4 23 ++ branchWord .third 5 23

theorem target_pairs : (word.map Prod.snd).count .op = 36 := by decide

/-- Keep the first arm's four target pairs. Across the other arms, use five
    openings, all 23 tips, and five closings of each in reverse order. -/
theorem larger_rival : Admits word 37 := by
  exact ⟨_,_,(.skip (.A,.op) (.skip (.A,.op) (.skip (.C,.op) (.skip (.A,.dot) (.skip (.C,.op) (.skip (.C,.op) (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) (.skip (.C,.dot) .empty))))))))))))))))))))))) (.skip (.C,.dot) .empty)) (.skip (.C,.dot) .empty)) (.skip (.C,.dot) .empty)) (.skip (.C,.op) (.skip (.U,.dot) (.skip (.U,.dot) (.skip (.G,.cl) (.skip (.U,.op) (.skip (.G,.dot) (.skip (.A,.cl) (.skip (.G,.cl) (.skip (.A,.dot) (.skip (.G,.cl) (.skip (.G,.cl) (.skip (.U,.cl) (.skip (.U,.cl) (.skip (.C,.op) (.skip (.C,.op) (.skip (.C,.op) (.skip (.A,.dot) (.skip (.C,.op) (.skip (.C,.op) (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.A,.op) (.U,.cl) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.C,.dot) (.G,.dot) rfl (.pair (.U,.cl) (.A,.op) rfl (.skip (.C,.dot) (.pair (.U,.cl) (.A,.op) rfl (.skip (.C,.dot) (.pair (.U,.cl) (.A,.op) rfl (.skip (.C,.dot) (.pair (.U,.cl) (.A,.op) rfl (.skip (.C,.dot) (.pair (.U,.cl) (.A,.op) rfl (.skip (.C,.op) (.skip (.U,.dot) (.skip (.U,.dot) (.skip (.G,.cl) (.skip (.U,.op) (.skip (.G,.dot) (.skip (.A,.cl) (.skip (.G,.cl) (.skip (.A,.dot) (.skip (.G,.cl) (.skip (.G,.cl) (.skip (.G,.cl) (.skip (.G,.cl) (.skip (.U,.op) (.skip (.G,.op) (.skip (.G,.op) (.skip (.A,.dot) (.skip (.G,.op) (.skip (.G,.op) .empty))))))))))))))))))) .empty)) .empty)) .empty)) .empty)) (.skip (.A,.op) .empty)) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.skip (.G,.dot) .empty)) (.skip (.G,.dot) .empty)) (.skip (.G,.dot) .empty)) (.skip (.G,.dot) .empty)) (.skip (.G,.dot) (.skip (.U,.cl) (.skip (.G,.op) (.skip (.U,.dot) (.skip (.U,.dot) (.skip (.C,.cl) (.skip (.U,.op) (.skip (.C,.dot) (.skip (.A,.cl) (.skip (.C,.cl) (.skip (.A,.dot) (.skip (.C,.cl) (.skip (.C,.cl) (.skip (.C,.cl) (.skip (.A,.cl) .empty))))))))))))))))))))))))))))))))))))))))))⟩

theorem fails_unique_test : ¬ (∀ ts k d, Fold word ts k d → ts ≠ word.map Prod.snd → k < 36) := by
  intro unique
  obtain ⟨ts,d,rival⟩ := larger_rival
  have cnt := opener_count rival
  have distinct : ts ≠ word.map Prod.snd := by
    intro he
    rw [he,target_pairs] at cnt
    omega
  have := unique _ _ _ rival distinct
  omega

end RNA.BoundaryCase
#print axioms RNA.BoundaryCase.fails_unique_test
