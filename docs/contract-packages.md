# Local contract packages

`rubyvow specs install MANIFEST --store PATH` copies a checked, local package into the store. `rubyvow specs list --store PATH` lists its metadata. `rubyvow specs audit --store PATH` rechecks the actual gem identity, payload presence, and SHA-256 digests.

The manifest format is [contract-package.schema.json](../schemas/contract-package.schema.json). It records a gem name, exact version and version range, a real `.gem` artifact, RBS, a nonempty contract JSON payload, a nonempty effects JSON payload, provenance, and verification scope. Each file path must stay inside the manifest directory. The store copies those files under `payload/` and rewrites the manifest paths to relative names.

Install and audit only report package integrity as `TESTED`. They cannot mark a package trusted, approve its contract, authenticate its provenance, or prove the declared behavior. A changed artifact, manifest version outside its range, gem artifact whose embedded identity disagrees with the manifest, missing contract/effect payload, or altered digest fails audit or install.

This is the local package mechanism, not the complete RV25/T37 gate. Real integration routes for ActiveRecord, an authorization gem, a job gem, and a Ruby-callable C extension are still required before T37 can be accepted.
