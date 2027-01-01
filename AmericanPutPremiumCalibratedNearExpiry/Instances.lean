/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Defs

/-!
# Instances of the model structure

The σ-algebra of a model is found by instance search, and its measure is a probability measure.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

attribute [instance] CalibratedMartingale.mΩ CalibratedMartingale.prob

end AmericanPutPremiumCalibratedNearExpiry
