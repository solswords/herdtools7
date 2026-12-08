func main() => integer
begin
  let address = read_register(1);
  let data = read_memory{64}(address);
  write_memory{64}(address, data);
  return 0;
end;
