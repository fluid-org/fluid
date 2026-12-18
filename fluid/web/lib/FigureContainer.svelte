<script lang="ts">
	import { onMount } from 'svelte';
	import './view-styles.css';

	let { draw } = $props();

	onMount(() => {
		draw('fig');
	});
</script>

<div id="fig">
	<div class="fig-loading">loading figure(s)</div>
</div>
