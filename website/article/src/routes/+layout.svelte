<script lang="ts">
	import '$shared/assets/css/styles.css';
	import '@fontsource/roboto/latin-300.css';
	import '@fontsource/roboto/latin-500.css';
	import '@fontsource/fira-code/400.css';

	import { version } from '@fluid-org/fluid';
	import { base } from '$app/paths';

	let { children } = $props();
</script>

<svelte:head>
	<meta name="generator" content="Fluid {version}" />
	<link rel="icon" href="{base}/favicon.ico" />
</svelte:head>


{@render children()}
