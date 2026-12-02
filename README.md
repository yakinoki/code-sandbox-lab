![ソースコードサイズ](https://img.shields.io/github/languages/code-size/yakinoki/code-sandbox-lab)


You can use the following commands to set up a virtual environment and install the necessary packages:

```sh
# Create a virtual environment (optional but recommended)
python -m venv venv

# Activate the virtual environment
# On Windows (Command Prompt)
venv\Scripts\activate
# On Windows (PowerShell)
venv\Scripts\Activate.ps1
# On macOS/Linux
source venv/bin/activate

# Install dependencies from requirements.txt
pip install -r requirements.txt
```

If you encounter an error like:

```vbnet
ERROR: Could not install packages due to an OSError: [Errno 2] No such file or directory: 'C:\\ci\\argon2-cffi_...'
```

Try installing the problematic package manually with no cache:
```sh
pip install --no-cache-dir argon2-cffi
```

Alternatively, if you're using conda, the following may help:
```sh
conda install -c conda-forge argon2-cffi
```

To exit (deactivate) the virtual environment, simply run:
```sh
deactivate
```

## Lean 4

This repository also has a Lean 4 project managed by Lake, using Mathlib.
Install Lean 4 with
[elan](https://leanprover-community.github.io/get_started.html), then open the
repository root in VS Code and install the recommended Lean 4 extension.

The project pins Lean 4.36.0 in `lean-toolchain`. From the repository root, run:

```sh
lake build
lake env lean TestCodes.lean
```

The article formalization is in `TestCodes/ConsecutiveProducts.lean`. It
proves that products of five and six consecutive positive integers are not
squares (`fallingProduct5_not_square`, `fallingProduct6_not_square`), and
that products of three and four consecutive positive integers are not cubes
(`risingProduct3_not_cube`, `risingProduct4_not_cube`). It also proves that
products of five consecutive positive integers are not cubes for starting
values `n ≥ 1` (`risingProduct5_not_cube`).

Add Lean modules under `TestCodes/`, import them from `TestCodes.lean`, and
register additional libraries or executables in `lakefile.lean`.

## GitHub Actions

A GitHub Action is configured to run the same `pre-commit` checks automatically on every push and pull request.

The workflow file is located at `.github/workflows/pre-commit.yml`.

No extra setup is required on GitHub; once the repository is pushed, the action will run automatically for:
- `push` to `main` or `master`
- `pull_request` targeting `main` or `master`
