<script lang="ts">
	import { onMount } from 'svelte';
	import { main } from '../../output-es/App.FigureElement';
	import './view-styles.css';

	let { graph } = $props();

	onMount(main);
</script>

<fluid-figure id="fig" {graph}></fluid-figure>
