var _SP_EL0: bits(64) = '0000000000000000000000000000000000000000000000000000000000001000';

func main() => integer
begin
    let addr_y = _SP_EL0;
    let addr_x = read_memory{64}(addr_y);
    let data_x = read_memory{32}(addr_x);
    let three = UInt(data_x);
    return 0;
end;
