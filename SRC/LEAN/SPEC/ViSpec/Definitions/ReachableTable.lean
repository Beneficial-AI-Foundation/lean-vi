import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineTabView
import CODE.Vi.Core.TempFile

/-!
# Reachable line tables

The tables the engine can build (`Vi.LineTab.Reachable`), used to state the `push` law.  Moved
from `PROOF/ViProofs/Lemmas/LineTab.lean`.
-/

namespace Vi.LineTab
open Vi.TempFile

/-- The tables the engine can build: from `empty`/`single` by the operations
of `CODE.Vi.Core.LineTab`. -/
inductive Reachable : LineTab → Prop
  | empty : Reachable LineTab.empty
  | single (v : Nat) : Reachable (single v)
  | setIfInBounds {t} (i v : Nat) : Reachable t → Reachable (t.setIfInBounds i v)
  | set! {t} (i v : Nat) : Reachable t → Reachable (t.set! i v)
  | modify {t} (i : Nat) (f : Nat → Nat) : Reachable t → Reachable (t.modify i f)
  | push {t} (v : Nat) : Reachable t → Reachable (t.push v)
  | pushZeros {t} (n : Nat) : Reachable t → Reachable (t.pushZeros n)
  | reverseRange {t} (lo hi : Nat) : Reachable t → Reachable (LineTab.reverseRange t lo hi)
  | rotate {t} (lo mid hi : Nat) : Reachable t → Reachable (LineTab.rotate t lo mid hi)
  | shiftUpLoop {t} (lo p : Nat) : Reachable t → Reachable (LineTab.shiftUpLoop t lo p)
  | shiftUp {t} (lo p : Nat) : Reachable t → Reachable (LineTab.shiftUp t lo p)
  | openSlot {t} (rdot top : Nat) : Reachable t → Reachable (LineTab.openSlot t rdot top)
  | copyDownLoop {t} (p q stop : Nat) : Reachable t → Reachable (LineTab.copyDownLoop t p q stop)
  | copyDown {t} (p q stop : Nat) : Reachable t → Reachable (LineTab.copyDown t p q stop)
  | copyAscLoop {t} (to src n i : Nat) : Reachable t → Reachable (LineTab.copyAscLoop t to src n i)
  | copyAsc {t} (to src n : Nat) : Reachable t → Reachable (LineTab.copyAsc t to src n)
  | copyDescLoop {t} (to src n : Nat) : Reachable t → Reachable (LineTab.copyDescLoop t to src n)
  | copyDesc {t} (to src n : Nat) : Reachable t → Reachable (LineTab.copyDesc t to src n)
  | clearMarksLoop {t} (lo hi : Nat) : Reachable t → Reachable (LineTab.clearMarksLoop t lo hi)
  | clearMarks {t} (lo hi : Nat) : Reachable t → Reachable (LineTab.clearMarks t lo hi)

end Vi.LineTab
