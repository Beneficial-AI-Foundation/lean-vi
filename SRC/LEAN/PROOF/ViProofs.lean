import PROOF.ViProofs.Lemmas.Regex
import PROOF.ViProofs.Lemmas.RegexProbe
import PROOF.ViProofs.Lemmas.Bytes
import PROOF.ViProofs.Lemmas.TempFile
import PROOF.ViProofs.Lemmas.TempEnd
import PROOF.ViProofs.Lemmas.LineTable
import PROOF.ViProofs.Lemmas.LineTab
import PROOF.ViProofs.Lemmas.EditSteps
import PROOF.ViProofs.Specs.SearchResultBounds
import PROOF.ViProofs.Specs.RecoveryFile
import PROOF.ViProofs.Specs.TextBuffers
import PROOF.ViProofs.Specs.FixesOfInheritedBugs
import PROOF.ViProofs.Specs.LineListEditing
import PROOF.ViProofs.Specs.Marks
import PROOF.ViProofs.Specs.LineTableStorage
import PROOF.ViProofs.Specs.TempFileAddresses
import PROOF.ViProofs.Specs.FastRoutines
import PROOF.ViProofs.Specs.LineTableEntries
import PROOF.ViProofs.Specs.IntegerCodec
import PROOF.ViProofs.Specs.StringLength
import PROOF.ViProofs.Specs.LineListModelOps
import PROOF.ViProofs.Specs.SearchResultCheck
import PROOF.ViProofs.Specs.RecoveryHeaderLayout
import PROOF.ViProofs.Specs.SavedLineTable
import PROOF.ViProofs.Specs.SwapAndBack

/-!
# ViProofs: the proofs of lean-vi

Root module of the `PROOF` library: it imports every proof module.  `Lemmas/` holds the proofs
about the pure core of the editor (byte strings, the temp-file format, the line table and its
`Array Nat` model, the regex wrapper).
-/
