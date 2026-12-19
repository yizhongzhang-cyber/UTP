#!/usr/bin/env bash
# Usage: bash .github/workflows/tag-release.sh 0.2.0
set -e
VERSION="${1:?Usage: tag-release.sh <version>}"
TAG="v$VERSION"
echo "Tagging $TAG..."
git tag -a "$TAG" -m "Release $TAG"
git push origin "$TAG"
echo "Tag pushed. GitHub Actions will build the release."
echo "Watch: https://github.com/yizhongzhang-cyber/UTP/actions"
