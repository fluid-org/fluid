#!/usr/bin/env bash
# Page assets: script, styles and fonts for pages with figure elements
set -xe
. "$(dirname "$0")/util/paths.sh"

ROBOTO=$(dirname "$(node -p "require.resolve('@fontsource/roboto/package.json')")")
FIRA_CODE=$(dirname "$(node -p "require.resolve('@fontsource/fira-code/package.json')")")

rm -rf "$WEB_ROOT"
mkdir -p "$WEB_ROOT/files"
yarn purs-backend-es bundle-app --no-build --main App.FigureElement --to "$WEB_ROOT/fluid.js" > /dev/null
cat web/lib/view-styles.css "$ROBOTO/latin-300.css" "$ROBOTO/latin-500.css" "$FIRA_CODE/400.css" \
   "../$WEBSITE_SHARED/assets/css/styles.css" > "$WEB_ROOT/fluid.css"
cp "$ROBOTO"/files/roboto-latin-{300,500}-normal.woff* "$FIRA_CODE"/files/fira-code-*-400-normal.woff* "$WEB_ROOT/files"
cp "$ROBOTO/LICENSE" "$WEB_ROOT/files/LICENSE-roboto"
cp "$FIRA_CODE/LICENSE" "$WEB_ROOT/files/LICENSE-fira-code"
